// Solver N-Queens kasus Walled, versi 2, varian CEPAT (untuk peringkat Fastest). Tim Sun Kolam.
//
// Branch and bound per segmen (seperti v1), tetapi seluruh keadaan berupa bitboard 6 x 64 bit:
//   - Segmen = potongan baris/kolom/diagonal di antara dua dinding; satu segmen paling banyak berisi satu ratu.
//   - A = sel yang masih boleh diberi ratu, disimpan dua kali: tata letak baris (b0..b2) dan kolom (k0..k2).
//   - Batas atas = ratu terpasang + min(segmen baris yang masih punya sel di A, idem kolom).
//   - Cabang pada segmen dengan pilihan paling sedikit. Segmen berisi tepat 1 sel dicari serentak di semua
//     segmen baris dan kolom dengan trik penjumlahan; selain itu MRV biasa di jenis yang batasnya paling ketat.
// Fase 1 mencari jumlah ratu maksimum M. Fase 2 menyimpan semua papan dengan M ratu.
#include "nqueens.h"

typedef unsigned long long u64;
typedef std::vector<std::vector<std::pair<int, int>>> Papan;

// Tata letak: satu garis (baris r atau kolom c) memakai 13 bit, yaitu 12 bit sel + 1 bit pemisah yang selalu 0,
// sehingga penjumlahan di satu garis tidak merambat ke garis berikutnya. Garis g ada di word g/4, mulai bit 13*(g%4).
//   tata letak baris: sel (r, c) di bit 13*(r%4) + c pada word r/4
//   tata letak kolom: sel (r, c) di bit 13*(c%4) + r pada word c/4
// Posisi ditulis sebagai satu angka 0..191 (word*64 + bit).
constexpr int posisiBaris(int r, int c) { return (r / 4) * 64 + (r % 4) * 13 + c; }
constexpr int posisiKolom(int r, int c) { return (c / 4) * 64 + (c % 4) * 13 + r; }

// Segmen (rangkaian bit 1 berurutan) di f yang memuat bit b.
inline u64 segmenDari(u64 f, int b) {
  u64 nolDiBawah = ~f & ((1ull << b) - 1);                      // dinding/pemisah di bawah b
  int awal = nolDiBawah ? 64 - __builtin_clzll(nolDiBawah) : 0;  // bit pertama segmen
  u64 atas = f & ~((1ull << awal) - 1);
  return atas & ~(atas + (1ull << awal));                        // penjumlahan menghapus rangkaian itu
}

struct PencariCepat {
  u64 F[2][3];               // sel bebas (bukan dinding), per tata letak
  u64 S[2][3];               // bit pertama setiap segmen: F & ~(F << 1)
  u64 E[2][3];               // bit terakhir setiap segmen: F & ~(F >> 1)
  int banyakSegmen[2];       // banyak segmen baris dan kolom
  u64 serang[144][6];        // sel di 4 segmen milik sel id (termasuk id): [0..2] tata letak baris, [3..5] kolom
  unsigned char sel[2][192]; // sel[t][posisi] = id sel (r*12 + c)
  unsigned char ratu[144];   // id sel ratu pada papan yang sedang dibangun
  int terbaik;               // fase 1: ratu terbanyak sejauh ini; sesudah fase 1: M
  Papan* hasil;

  template <int FASE>
  void cari(int k, u64 b0, u64 b1, u64 b2, u64 k0, u64 k1, u64 k2);
};

// noinline + dua pemanggil (fase 2 dan papan tanpa sel bebas): Binaryen menyalin fungsi yang hanya punya satu
// pemanggil ke dalam pemanggilnya, dan rekursi yang membengkak terukur lebih lambat.
__attribute__((noinline)) void simpanPapan(Papan* hasil, const unsigned char* ratu, int k) {
  hasil->emplace_back(k);
  std::pair<int, int>* v = hasil->back().data();
  for (int i = 0; i < k; ++i) v[i] = std::pair<int, int>(ratu[i] / 12, ratu[i] % 12);
}

template <int FASE>
void PencariCepat::cari(int k, u64 b0, u64 b1, u64 b2, u64 k0, u64 k1, u64 k2) {
  for (;;) {  // langkah terpaksa (satu-satunya anak) diulang di sini, tanpa rekursi
  // Untuk tiap tata letak t dan word w, dengan Z = F & ~A dan C = Z + S ("jumlahkan" setiap segmen dari bit
  // pertamanya; bawaan merambat lewat sel bebas yang bukan A dan berhenti di sel A pertama):
  //   C & ~F      : segmen tanpa sel A, bawaannya keluar ke bit di atas segmen (di luar F) -> untuk batas atas
  //   C & A       : sel A pertama di setiap segmen
  //   (C | A) & F : sel dari A pertama sampai ujung segmen (P)
  //   P2          : sama dengan P untuk A tanpa sel pertamanya, jadi mulai dari sel A kedua
  //   P & ~P2 & E : ujung segmen yang berisi tepat satu sel A (tunggal)
  int penuh[2] = {0, 0};
  u64 tunggal[2][3];
  {
    const u64 a6[6] = {b0, b1, b2, k0, k1, k2};
    for (int t = 0; t < 2; ++t)
      for (int w = 0; w < 3; ++w) {
        u64 f = F[t][w], sa = S[t][w], aa = a6[3 * t + w];
        u64 c = (f & ~aa) + sa;
        penuh[t] += __builtin_popcountll(c & ~f);
        u64 p = (c | aa) & f;
        u64 a2 = aa & ~c;  // A tanpa sel pertama
        u64 p2 = (((f & ~a2) + sa) | a2) & f;
        tunggal[t][w] = p & ~p2 & E[t][w];
      }
  }
  int hb = banyakSegmen[0] - penuh[0], hk = banyakSegmen[1] - penuh[1];  // segmen yang masih punya sel A
  int t0 = hk < hb ? 1 : 0;  // jenis paling ketat
  int sisa = t0 ? hk : hb;
  if (sisa == 0) {  // A kosong: papan selesai (dan maksimal)
    if (FASE == 1) {
      if (k > terbaik) terbaik = k;
    } else if (k == terbaik) {
      simpanPapan(hasil, ratu, k);
    }
    return;
  }
  int batas = k + sisa;
  if (FASE == 1 ? batas <= terbaik : batas < terbaik) return;
  // Mengosongkan satu segmen jenis t menurunkan batas jenis itu tepat 1: boleh hanya jika masih lolos.
  bool boleh[2];
  boleh[0] = FASE == 1 ? k + hb - 1 > terbaik : k + hb - 1 >= terbaik;
  boleh[1] = FASE == 1 ? k + hk - 1 > terbaik : k + hk - 1 >= terbaik;
  // Pilih segmen: tunggal dari jenis yang tidak boleh kosong (langkah terpaksa), lalu tunggal mana pun,
  // lalu MRV biasa di jenis t0.
  int tPilih = -1, wPilih = 0;
  u64 sPilih = 0;
  for (int u = 0; u < 4 && tPilih < 0; ++u) {
    int t = u & 1;
    if ((u < 2) == boleh[t]) continue;  // u = 0,1: jenis yang tidak boleh kosong; u = 2,3: sisanya
    for (int w = 0; w < 3; ++w)
      if (tunggal[t][w]) {
        tPilih = t;
        wPilih = w;
        sPilih = segmenDari(F[t][w], __builtin_ctzll(tunggal[t][w]));
        break;
      }
  }
  if (tPilih < 0) {  // tidak ada segmen tunggal: segmen tersempit jenis t0 (berisi >= 2 sel)
    tPilih = t0;
    const u64 a3[3] = {t0 ? k0 : b0, t0 ? k1 : b1, t0 ? k2 : b2};
    int kecil = 99;
    for (int w = 0; w < 3 && kecil > 2; ++w) {
      u64 m = a3[w];
      while (m) {
        u64 sg = segmenDari(F[t0][w], __builtin_ctzll(m));
        int jumlah = __builtin_popcountll(a3[w] & sg);
        if (jumlah < kecil) {
          kecil = jumlah;
          wPilih = w;
          sPilih = sg;
          if (jumlah <= 2) break;
        }
        m &= ~sg;
      }
    }
  }
  const u64 aw = tPilih ? (wPilih == 0 ? k0 : wPilih == 1 ? k1 : k2) : (wPilih == 0 ? b0 : wPilih == 1 ? b1 : b2);
  u64 calon = aw & sPilih;  // sel A di segmen terpilih
  bool bolehKosong = boleh[tPilih];
  if (!bolehKosong && (calon & (calon - 1)) == 0) {  // satu-satunya anak: lanjutkan di sini tanpa rekursi
    int id = sel[tPilih][wPilih * 64 + __builtin_ctzll(calon)];
    const u64* s = serang[id];
    ratu[k] = (unsigned char)id;
    ++k;
    b0 &= ~s[0]; b1 &= ~s[1]; b2 &= ~s[2]; k0 &= ~s[3]; k1 &= ~s[4]; k2 &= ~s[5];
    continue;
  }
  // Cabang 1..: ratu di salah satu sel calon
  for (u64 m = calon; m; m &= m - 1) {
    int id = sel[tPilih][wPilih * 64 + __builtin_ctzll(m)];
    const u64* s = serang[id];
    ratu[k] = (unsigned char)id;
    cari<FASE>(k + 1, b0 & ~s[0], b1 & ~s[1], b2 & ~s[2], k0 & ~s[3], k1 & ~s[4], k2 & ~s[5]);
  }
  // Cabang terakhir: segmen terpilih dibiarkan kosong (semua selnya keluar dari A)
  if (bolehKosong) {
    u64 hapus[6] = {0, 0, 0, 0, 0, 0};
    for (u64 m = calon; m; m &= m - 1) {
      int id = sel[tPilih][wPilih * 64 + __builtin_ctzll(m)];
      int pb = posisiBaris(id / 12, id % 12), pk = posisiKolom(id / 12, id % 12);
      hapus[pb >> 6] |= 1ull << (pb & 63);
      hapus[3 + (pk >> 6)] |= 1ull << (pk & 63);
    }
    cari<FASE>(k, b0 & ~hapus[0], b1 & ~hapus[1], b2 & ~hapus[2], k0 & ~hapus[3], k1 & ~hapus[4], k2 & ~hapus[5]);
  }
  return;
  }
}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  Papan hasil;
  if (n < 1 || n > 12) return hasil;  // di luar ukuran yang didukung tata letak
  PencariCepat p;
  for (int t = 0; t < 2; ++t)
    for (int w = 0; w < 3; ++w) p.F[t][w] = 0;
  int banyakBebas = 0;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      if (grid[r][c] != 'W') {
        int pb = posisiBaris(r, c), pk = posisiKolom(r, c);
        p.F[0][pb >> 6] |= 1ull << (pb & 63);
        p.F[1][pk >> 6] |= 1ull << (pk & 63);
        p.sel[0][pb] = p.sel[1][pk] = (unsigned char)(r * 12 + c);
        for (int w = 0; w < 6; ++w) p.serang[r * 12 + c][w] = 0;
        ++banyakBebas;
      }
  if (banyakBebas == 0) {  // tidak terjadi untuk W <= N*N - 1, tetapi dijaga: satu papan tanpa ratu
    simpanPapan(&hasil, p.ratu, 0);
    return hasil;
  }
  for (int t = 0; t < 2; ++t) {
    p.banyakSegmen[t] = 0;
    for (int w = 0; w < 3; ++w) {
      p.S[t][w] = p.F[t][w] & ~(p.F[t][w] << 1);
      p.E[t][w] = p.F[t][w] & ~(p.F[t][w] >> 1);
      p.banyakSegmen[t] += __builtin_popcountll(p.S[t][w]);
    }
  }
  // serang[id]: untuk setiap segmen (4 arah) kumpulkan selnya, lalu OR-kan ke setiap sel di segmen itu.
  const int dr[4] = {0, 1, 1, 1}, dc[4] = {1, 0, 1, -1};  // baris, kolom, diagonal "\", diagonal "/"
  for (int t = 0; t < 4; ++t)
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c) {
        if (grid[r][c] == 'W') continue;
        int pr = r - dr[t], pc = c - dc[t];
        if (pr >= 0 && pc >= 0 && pc < n && grid[pr][pc] != 'W') continue;  // bukan sel pertama segmen
        u64 m[6] = {0, 0, 0, 0, 0, 0};
        for (int y = r, x = c; y < n && x >= 0 && x < n && grid[y][x] != 'W'; y += dr[t], x += dc[t]) {
          int pb = posisiBaris(y, x), pk = posisiKolom(y, x);
          m[pb >> 6] |= 1ull << (pb & 63);
          m[3 + (pk >> 6)] |= 1ull << (pk & 63);
        }
        for (int y = r, x = c; y < n && x >= 0 && x < n && grid[y][x] != 'W'; y += dr[t], x += dc[t])
          for (int w = 0; w < 6; ++w) p.serang[y * 12 + x][w] |= m[w];
      }
  p.hasil = &hasil;
  p.terbaik = 0;
  p.cari<1>(0, p.F[0][0], p.F[0][1], p.F[0][2], p.F[1][0], p.F[1][1], p.F[1][2]);  // fase 1: M = p.terbaik
  p.cari<2>(0, p.F[0][0], p.F[0][1], p.F[0][2], p.F[1][0], p.F[1][1], p.F[1][2]);  // fase 2: simpan papan
  return hasil;
}
