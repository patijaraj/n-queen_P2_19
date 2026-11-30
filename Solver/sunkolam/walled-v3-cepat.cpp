// Solver N-Queens kasus Walled, versi 3, varian CEPAT (untuk peringkat Fastest). Tim Sun Kolam.
//
// Branch and bound per segmen (sama dengan v2): segmen = potongan baris/kolom/diagonal di antara dinding, dan satu
// segmen paling banyak berisi satu ratu. A = sel yang masih boleh diberi ratu, disimpan dua kali sebagai bitboard
// (tata letak baris dan tata letak kolom). Batas atas = ratu terpasang + min(segmen baris yang masih punya sel A,
// segmen kolom yang masih punya sel A). Fase 1 mencari jumlah ratu maksimum M; fase 2 menyimpan semua papan dengan M ratu.
// Yang baru di v3 (alasan dan ukurannya di catatan/rencana-walled-v3.md):
//   1. Pemindaian lebih murah: A selalu di dalam F, jadi F & ~A = F ^ A. Segmen yang berisi 0, tepat 1, tepat 2
//      (dan untuk N <= 10 tepat 3) sel A dikenali dari bit "bawaan keluar segmen" pada beberapa penjumlahan.
//   2. Urutan memilih segmen: tunggal wajib (langkah terpaksa), ganda wajib (segmen berisi tepat 2 sel di jenis yang
//      tidak boleh dikosongkan: 2 cabang), [N <= 10: tiga wajib], tunggal yang boleh dikosongkan, segmen tersempit.
//   3. Lebar garis mengikuti N (N + 1 bit per garis): N <= 7 cukup 1 word per tata letak, N = 8..10 cukup 2 word.
//      Pencarian di-template pada banyak word W, sehingga N kecil tidak memindai word kosong.
//   4. Dua ratu terakhir di fase 2 tidak dicari lagi: semua pasangan sel A yang tidak saling serang langsung disimpan.
#include "nqueens.h"

typedef unsigned long long u64;
typedef std::vector<std::vector<std::pair<int, int>>> Papan;

// Segmen (rangkaian bit 1 berurutan) di f yang memuat bit b.
inline u64 segmenDari(u64 f, int b) {
  u64 nolDiBawah = ~f & ((1ull << b) - 1);                      // dinding/pemisah di bawah b
  int awal = nolDiBawah ? 64 - __builtin_clzll(nolDiBawah) : 0;  // bit pertama segmen
  u64 atas = f & ~((1ull << awal) - 1);
  return atas & ~(atas + (1ull << awal));                        // penjumlahan menghapus rangkaian itu
}

struct PencariCepat {
  u64 F[2][3];               // sel bebas (bukan dinding), per tata letak (0 = baris, 1 = kolom) dan word
  u64 S[2][3];               // bit pertama setiap segmen: F & ~(F << 1)
  u64 NF[2][3];              // ~F: dinding, pemisah antargaris, dan bit di luar papan
  int banyakSegmen[2];       // banyak segmen baris dan kolom
  u64 serang[144][6];        // sel di 4 segmen milik sel id (termasuk id): [0..2] tata letak baris, [3..5] kolom
  unsigned char sel[2][192]; // sel[t][posisi] = id sel (r*12 + c)
  unsigned char posB[144];   // posisi sel id di tata letak baris (word*64 + bit)
  unsigned char posK[144];   // posisi sel id di tata letak kolom
  unsigned char ratu[144];   // id sel ratu pada papan yang sedang dibangun
  int terbaik;               // fase 1: ratu terbanyak sejauh ini; sesudah fase 1: M
  Papan* hasil;

  template <int FASE, int W>
  void cari(int k, u64 b0, u64 b1, u64 b2, u64 k0, u64 k1, u64 k2);
  template <int W>
  void jalankan();
};

// noinline + dua pemanggil (fase 2 dan papan tanpa sel bebas): Binaryen menyalin fungsi yang hanya punya satu
// pemanggil ke dalam pemanggilnya, dan rekursi yang membengkak terukur lebih lambat.
__attribute__((noinline)) void simpanPapan(Papan* hasil, const unsigned char* ratu, int k) {
  hasil->emplace_back(k);
  std::pair<int, int>* v = hasil->back().data();
  for (int i = 0; i < k; ++i) v[i] = std::pair<int, int>(ratu[i] / 12, ratu[i] % 12);
}

// FASE 1: cari M (pangkas jika batas <= rekor). FASE 2: simpan semua papan dengan M ratu (pangkas jika batas < M).
// W = banyak word per tata letak. b0..b2 = A di tata letak baris, k0..k2 = A di tata letak kolom, k = ratu terpasang.
template <int FASE, int W>
void PencariCepat::cari(int k, u64 b0, u64 b1, u64 b2, u64 k0, u64 k1, u64 k2) {
  for (;;) {  // langkah terpaksa (satu-satunya anak) diulang di sini, tanpa rekursi
  if (FASE == 2 && k + 2 >= terbaik) {
    // Sisa ratu r = M - k <= 2. Karena M maksimum, setiap r sel A yang tidak saling serang membentuk papan M
    // (sel A lain yang bebas dari keduanya akan memberi M + 1 ratu, mustahil), dan subpohon ini tidak punya papan
    // lain. Jadi papannya didaftar langsung: r = 0 papan ini, r = 1 setiap sel A, r = 2 setiap pasangan x < y.
    if (k == terbaik) {
      simpanPapan(hasil, ratu, k);
      return;
    }
    const u64 a3[3] = {b0, b1, b2};
    for (int w = 0; w < W; ++w)
      for (u64 m = a3[w]; m; m &= m - 1) {
        int id = sel[0][w * 64 + __builtin_ctzll(m)];
        ratu[k] = (unsigned char)id;
        if (k + 1 == terbaik) {
          simpanPapan(hasil, ratu, k + 1);
          continue;
        }
        const u64* s = serang[id];
        u64 y = m & (m - 1) & ~s[w];  // sel A sesudah x di word yang sama, yang tidak diserang x
        for (int w2 = w;;) {
          for (; y; y &= y - 1) {
            ratu[k + 1] = sel[0][w2 * 64 + __builtin_ctzll(y)];
            simpanPapan(hasil, ratu, k + 2);
          }
          if (++w2 == W) break;
          y = a3[w2] & ~s[w2];  // word sesudahnya: semua selnya sesudah x
        }
      }
    return;
  }
  // Untuk tiap tata letak t dan word w (A di dalam F, jadi F & ~A = F ^ A):
  //   C1 = (F ^ A) + S   : "jumlahkan" setiap segmen dari bit pertamanya. Bawaan merambat lewat sel bebas yang bukan A
  //                        dan berhenti di sel A pertama; jika segmen tidak punya sel A, bawaan keluar ke bit di atas
  //                        ujung segmen (dinding/pemisah, di luar F). Jadi C1 & ~F = penanda segmen kosong.
  //   A2 = A & ~C1       : A tanpa sel A pertama tiap segmen; C2 = (F ^ A2) + S keluar segmen jika segmen punya <= 1 sel A.
  //   A3 = A2 & ~C2      : A tanpa dua sel A pertama;          C3 = (F ^ A3) + S keluar jika <= 2 sel A (dst. untuk A4).
  //   tunggal = (C2 ^ C1) & ~F : penanda segmen berisi tepat 1 sel A;  ganda = (C3 ^ C2) & ~F : tepat 2;  tiga: tepat 3.
  // Penanda selalu di bit tepat sesudah ujung segmennya.
  int penuh[2] = {0, 0};
  u64 tunggal[2][3], ganda[2][3];
  constexpr bool TIGA = W <= 2;  // "tiga wajib" hanya untuk N <= 10: di N = 11, 12 (6 word) terukur lebih lambat
  u64 tiga[2][3];
  {
    const u64 a6[6] = {b0, b1, b2, k0, k1, k2};
    for (int t = 0; t < 2; ++t)
      for (int w = 0; w < W; ++w) {
        u64 f = F[t][w], sa = S[t][w], nf = NF[t][w], aa = a6[3 * t + w];
        u64 c1 = (f ^ aa) + sa;
        u64 keluar1 = c1 & nf;
        penuh[t] += __builtin_popcountll(keluar1);
        u64 a2 = aa & ~c1;
        u64 c2 = (f ^ a2) + sa;
        u64 keluar2 = c2 & nf;
        tunggal[t][w] = keluar2 ^ keluar1;
        u64 a3 = a2 & ~c2;
        u64 c3 = (f ^ a3) + sa;
        u64 keluar3 = c3 & nf;
        ganda[t][w] = keluar3 ^ keluar2;
        if (TIGA) {
          u64 a4 = a3 & ~c3;
          tiga[t][w] = (((f ^ a4) + sa) & nf) ^ keluar3;
        }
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
  // Pilih segmen, berurutan (u genap = baris, u ganjil = kolom):
  //   tunggal wajib (langkah terpaksa) -> ganda wajib (2 cabang) -> [N <= 10: tiga wajib] -> tunggal boleh kosong
  //   (2 cabang: ratu atau kosong). "Wajib" = jenis yang tidak boleh dikosongkan. Di tiap tahap diambil penanda
  //   tertinggi (word terakhir dulu): sedikit lebih cepat dari terendah di papan uji.
  int tPilih = -1, wPilih = 0;
  u64 sPilih = 0;
  for (int u = 0; u < (TIGA ? 8 : 6) && tPilih < 0; ++u) {
    int t = u & 1;
    if ((u < (TIGA ? 6 : 4)) == boleh[t]) continue;
    const u64* x = (u >> 1) == 1 ? ganda[t] : (TIGA && (u >> 1) == 2) ? tiga[t] : tunggal[t];
    for (int w = W - 1; w >= 0; --w)
      if (x[w]) {
        tPilih = t;
        wPilih = w;
        sPilih = segmenDari(F[t][w], 62 - __builtin_clzll(x[w]));  // bit tertinggi - 1 = ujung segmen
        break;
      }
  }
  if (tPilih < 0) {  // tidak ada yang cocok: segmen tersempit jenis t0 (berisi >= 2 sel)
    tPilih = t0;
    const u64 a3[3] = {t0 ? k0 : b0, t0 ? k1 : b1, t0 ? k2 : b2};
    int kecil = 99;
    for (int w = 0; w < W && kecil > 2; ++w) {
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
    cari<FASE, W>(k + 1, b0 & ~s[0], b1 & ~s[1], b2 & ~s[2], k0 & ~s[3], k1 & ~s[4], k2 & ~s[5]);
  }
  // Cabang terakhir: segmen terpilih dibiarkan kosong (semua selnya keluar dari A di kedua tata letak)
  if (bolehKosong) {
    u64 hapus[6] = {0, 0, 0, 0, 0, 0};
    for (u64 m = calon; m; m &= m - 1) {
      int id = sel[tPilih][wPilih * 64 + __builtin_ctzll(m)];
      int pb = posB[id], pk = posK[id];
      hapus[pb >> 6] |= 1ull << (pb & 63);
      hapus[3 + (pk >> 6)] |= 1ull << (pk & 63);
    }
    cari<FASE, W>(k, b0 & ~hapus[0], b1 & ~hapus[1], b2 & ~hapus[2], k0 & ~hapus[3], k1 & ~hapus[4], k2 & ~hapus[5]);
  }
  return;
  }
}

template <int W>
void PencariCepat::jalankan() {
  terbaik = 0;
  cari<1, W>(0, F[0][0], F[0][1], F[0][2], F[1][0], F[1][1], F[1][2]);  // fase 1: M = terbaik
  cari<2, W>(0, F[0][0], F[0][1], F[0][2], F[1][0], F[1][1], F[1][2]);  // fase 2: simpan papan
}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  Papan hasil;
  if (n < 1 || n > 12) return hasil;  // di luar ukuran yang didukung tata letak
  PencariCepat p;
  // Tata letak: satu garis (baris r atau kolom c) memakai L = n + 1 bit, yaitu n bit sel + 1 bit pemisah yang selalu 0,
  // sehingga penjumlahan di satu garis tidak merambat ke garis berikutnya. Satu word memuat G = 64 / L garis; garis g
  // ada di word g / G mulai bit L * (g % G). Banyak word per tata letak: W = 1 (n <= 7), 2 (n = 8..10), 3 (n = 11, 12).
  const int L = n + 1, G = 64 / L, W = (n + G - 1) / G;
  for (int t = 0; t < 2; ++t)
    for (int w = 0; w < 3; ++w) p.F[t][w] = 0;
  int banyakBebas = 0;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      if (grid[r][c] != 'W') {
        int id = r * 12 + c;
        int pb = (r / G) * 64 + (r % G) * L + c, pk = (c / G) * 64 + (c % G) * L + r;
        p.posB[id] = (unsigned char)pb;
        p.posK[id] = (unsigned char)pk;
        p.F[0][pb >> 6] |= 1ull << (pb & 63);
        p.F[1][pk >> 6] |= 1ull << (pk & 63);
        p.sel[0][pb] = p.sel[1][pk] = (unsigned char)id;
        for (int w = 0; w < 6; ++w) p.serang[id][w] = 0;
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
      p.NF[t][w] = ~p.F[t][w];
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
          int pb = p.posB[y * 12 + x], pk = p.posK[y * 12 + x];
          m[pb >> 6] |= 1ull << (pb & 63);
          m[3 + (pk >> 6)] |= 1ull << (pk & 63);
        }
        for (int y = r, x = c; y < n && x >= 0 && x < n && grid[y][x] != 'W'; y += dr[t], x += dc[t])
          for (int w = 0; w < 6; ++w) p.serang[y * 12 + x][w] |= m[w];
      }
  p.hasil = &hasil;
  if (W == 1) p.jalankan<1>();
  else if (W == 2) p.jalankan<2>();
  else p.jalankan<3>();
  return hasil;
}
