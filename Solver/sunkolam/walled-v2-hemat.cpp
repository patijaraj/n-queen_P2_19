// Solver N-Queens kasus Walled, versi 2, varian HEMAT (untuk peringkat Lightest). Tim Sun Kolam.
//
// Algoritmanya sama dengan walled-v2-cepat (branch and bound per segmen di atas bitboard), tetapi tanpa tabel apa
// pun: seluruh keadaan dikirim sebagai argumen fungsi (angka 64 bit), sehingga di WASM keadaan itu tinggal di
// "locals" mesin dan tidak menulis satu byte pun ke stack memori. Serangan sebuah ratu dihitung di tempat dengan
// menelusuri 8 arah sampai dinding. Memori yang ditulis hanya hasil yang dikembalikan, dan hasil itu dipesan pas:
// fase 1 mencari M, fase 2 menghitung papan dengan M ratu, lalu reserve, lalu fase 3 mengulang fase 2 sambil menyimpan.
#include "nqueens.h"

typedef unsigned long long u64;
typedef std::vector<std::vector<std::pair<int, int>>> Papan;

// Tata letak (sama dengan varian cepat): satu garis memakai 13 bit (12 sel + 1 pemisah 0), 4 garis per word.
//   tata letak baris: sel (r, c) di bit 13*(r%4) + c pada word r/4
//   tata letak kolom: sel (r, c) di bit 13*(c%4) + r pada word c/4
constexpr int posisiBaris(int r, int c) { return (r / 4) * 64 + (r % 4) * 13 + c; }
constexpr int posisiKolom(int r, int c) { return (c / 4) * 64 + (c % 4) * 13 + r; }

// Bit ke-p (0..191) dari bitboard (x0, x1, x2).
inline bool adaBit(u64 x0, u64 x1, u64 x2, int p) {
  u64 x = p < 64 ? x0 : p < 128 ? x1 : x2;
  return (x >> (p & 63)) & 1;
}
// Hapus bit ke-p dari bitboard (x0, x1, x2).
inline void hapusBit(u64& x0, u64& x1, u64& x2, int p) {
  u64 m = 1ull << (p & 63);
  if (p < 64) x0 &= ~m;
  else if (p < 128) x1 &= ~m;
  else x2 &= ~m;
}
// Segmen (rangkaian bit 1 berurutan) di f yang memuat bit b.
inline u64 segmenDari(u64 f, int b) {
  u64 nolDiBawah = ~f & ((1ull << b) - 1);
  int awal = nolDiBawah ? 64 - __builtin_clzll(nolDiBawah) : 0;
  u64 atas = f & ~((1ull << awal) - 1);
  return atas & ~(atas + (1ull << awal));
}
// Satu word satu tata letak (penjelasan lengkap di varian cepat): banyak segmen tanpa sel di a, dan `tunggal` =
// bit ujung segmen yang berisi tepat satu sel di a.
inline int periksaWord(u64 f, u64 a, u64& tunggal) {
  u64 s = f & ~(f << 1), e = f & ~(f >> 1);  // bit pertama dan terakhir setiap segmen
  u64 c = (f & ~a) + s;
  u64 dariPertama = (c | a) & f;
  u64 a2 = a & ~c;
  u64 dariKedua = (((f & ~a2) + s) | a2) & f;
  tunggal = dariPertama & ~dariKedua & e;
  return __builtin_popcountll(c & ~f);
}
inline int banyakSegmen(u64 f0, u64 f1, u64 f2) {
  return __builtin_popcountll(f0 & ~(f0 << 1)) + __builtin_popcountll(f1 & ~(f1 << 1)) +
         __builtin_popcountll(f2 & ~(f2 << 1));
}

// Simpan papan dari bitboard ratu q (tata letak baris). noinline + dua pemanggil (lihat varian cepat).
__attribute__((noinline)) void simpanPapan(Papan* hasil, u64 q0, u64 q1, u64 q2, int k) {
  hasil->emplace_back(k);
  std::pair<int, int>* v = hasil->back().data();
  int i = 0;
  for (int w = 0; w < 3; ++w)
    for (u64 m = w == 0 ? q0 : w == 1 ? q1 : q2; m; m &= m - 1) {
      int b = __builtin_ctzll(m);
      v[i++] = std::pair<int, int>(4 * w + b / 13, b % 13);
    }
}

// Pencarian. FASE 1: kembalikan ratu terbanyak (rekor dikirim lewat `terbaik`). FASE 2: kembalikan banyak papan
// dengan k == terbaik, dan simpan jika hasil != nullptr.
//   b0..b2, k0..k2 : A (sel yang masih boleh diberi ratu) di tata letak baris dan kolom
//   q0..q2         : ratu terpasang (tata letak baris)
//   f0..f2, g0..g2 : sel bebas di tata letak baris dan kolom (tetap)
template <int FASE>
int cari(int k, u64 b0, u64 b1, u64 b2, u64 k0, u64 k1, u64 k2, u64 q0, u64 q1, u64 q2, u64 f0, u64 f1, u64 f2,
         u64 g0, u64 g1, u64 g2, int terbaik, Papan* hasil) {
  int jumlah = 0;  // fase 2: banyak papan
  for (;;) {      // langkah terpaksa diulang di sini, tanpa rekursi
    u64 tb0, tb1, tb2, tk0, tk1, tk2;
    int hb = banyakSegmen(f0, f1, f2) - periksaWord(f0, b0, tb0) - periksaWord(f1, b1, tb1) - periksaWord(f2, b2, tb2);
    int hk = banyakSegmen(g0, g1, g2) - periksaWord(g0, k0, tk0) - periksaWord(g1, k1, tk1) - periksaWord(g2, k2, tk2);
    int t0 = hk < hb ? 1 : 0;
    int sisa = t0 ? hk : hb;
    if (sisa == 0) {  // A kosong: papan selesai
      if (FASE == 1) return k > terbaik ? k : terbaik;
      if (k == terbaik) {
        if (hasil != nullptr) simpanPapan(hasil, q0, q1, q2, k);
        ++jumlah;
      }
      return jumlah;
    }
    int batas = k + sisa;
    if (FASE == 1 ? batas <= terbaik : batas < terbaik) return FASE == 1 ? terbaik : jumlah;
    bool bolehB = FASE == 1 ? k + hb - 1 > terbaik : k + hb - 1 >= terbaik;
    bool bolehK = FASE == 1 ? k + hk - 1 > terbaik : k + hk - 1 >= terbaik;
    // Pilih segmen: tunggal yang tidak boleh kosong, lalu tunggal yang boleh kosong, lalu MRV di jenis t0.
    int t = -1, w = 0;
    u64 ujung = 0;
    for (int u = 0; u < 4 && t < 0; ++u) {
      int tt = u & 1;
      if ((u < 2) == (tt ? bolehK : bolehB)) continue;
      u64 x0 = tt ? tk0 : tb0, x1 = tt ? tk1 : tb1, x2 = tt ? tk2 : tb2;
      if (x0 | x1 | x2) {
        t = tt;
        w = x0 ? 0 : x1 ? 1 : 2;
        ujung = x0 ? x0 : x1 ? x1 : x2;
      }
    }
    u64 seg;
    if (t >= 0) {
      u64 f = t ? (w == 0 ? g0 : w == 1 ? g1 : g2) : (w == 0 ? f0 : w == 1 ? f1 : f2);
      seg = segmenDari(f, __builtin_ctzll(ujung));
    } else {
      t = t0;
      int kecil = 99;
      seg = 0;
      for (int ww = 0; ww < 3 && kecil > 2; ++ww) {
        u64 a = t ? (ww == 0 ? k0 : ww == 1 ? k1 : k2) : (ww == 0 ? b0 : ww == 1 ? b1 : b2);
        u64 f = t ? (ww == 0 ? g0 : ww == 1 ? g1 : g2) : (ww == 0 ? f0 : ww == 1 ? f1 : f2);
        for (u64 m = a; m;) {
          u64 sg = segmenDari(f, __builtin_ctzll(m));
          int isi = __builtin_popcountll(a & sg);
          if (isi < kecil) {
            kecil = isi;
            w = ww;
            seg = sg;
            if (isi <= 2) break;
          }
          m &= ~sg;
        }
      }
    }
    u64 calon = seg & (t ? (w == 0 ? k0 : w == 1 ? k1 : k2) : (w == 0 ? b0 : w == 1 ? b1 : b2));
    bool bolehKosong = t ? bolehK : bolehB;
    bool terpaksa = !bolehKosong && (calon & (calon - 1)) == 0;
    // Cabang "ratu di sel x" untuk setiap sel calon (atau satu langkah terpaksa)
    for (u64 m = calon; m; m &= m - 1) {
      int b = __builtin_ctzll(m);  // posisi bit di word w tata letak t
      int r = t ? b % 13 : 4 * w + b / 13, c = t ? 4 * w + b / 13 : b % 13;
      u64 nb0 = b0, nb1 = b1, nb2 = b2, nk0 = k0, nk1 = k1, nk2 = k2;
      hapusBit(nb0, nb1, nb2, posisiBaris(r, c));
      hapusBit(nk0, nk1, nk2, posisiKolom(r, c));
      for (int arah = 0; arah < 8; ++arah) {  // 8 arah serangan, berhenti di dinding atau tepi papan
        int dr = arah < 3 ? -1 : arah < 5 ? 0 : 1;
        int dc = arah == 3 ? -1 : arah == 4 ? 1 : (arah == 0 || arah == 5) ? -1 : (arah == 1 || arah == 6) ? 0 : 1;
        for (int y = r + dr, x = c + dc; y >= 0 && x >= 0 && y < 12 && x < 12 && adaBit(f0, f1, f2, posisiBaris(y, x));
             y += dr, x += dc) {
          hapusBit(nb0, nb1, nb2, posisiBaris(y, x));
          hapusBit(nk0, nk1, nk2, posisiKolom(y, x));
        }
      }
      u64 nq0 = q0, nq1 = q1, nq2 = q2, satu = 1ull << (posisiBaris(r, c) & 63);
      if (posisiBaris(r, c) < 64) nq0 |= satu; else if (posisiBaris(r, c) < 128) nq1 |= satu; else nq2 |= satu;
      if (terpaksa) {  // satu-satunya anak: lanjutkan di sini
        b0 = nb0, b1 = nb1, b2 = nb2, k0 = nk0, k1 = nk1, k2 = nk2, q0 = nq0, q1 = nq1, q2 = nq2;
        ++k;
        break;
      }
      int r2 = cari<FASE>(k + 1, nb0, nb1, nb2, nk0, nk1, nk2, nq0, nq1, nq2, f0, f1, f2, g0, g1, g2, terbaik, hasil);
      if (FASE == 1) terbaik = r2;
      else jumlah += r2;
    }
    if (terpaksa) continue;
    // Cabang terakhir: segmen terpilih dibiarkan kosong (semua selnya keluar dari A di kedua tata letak)
    int ht = t ? hk : hb;  // dihitung ulang: di fase 1 rekor bisa naik selama cabang-cabang di atas
    if (FASE == 1 ? k + ht - 1 > terbaik : bolehKosong) {
      u64 nb0 = b0, nb1 = b1, nb2 = b2, nk0 = k0, nk1 = k1, nk2 = k2;
      for (u64 m = calon; m; m &= m - 1) {
        int b = __builtin_ctzll(m);
        int r = t ? b % 13 : 4 * w + b / 13, c = t ? 4 * w + b / 13 : b % 13;
        hapusBit(nb0, nb1, nb2, posisiBaris(r, c));
        hapusBit(nk0, nk1, nk2, posisiKolom(r, c));
      }
      int r2 = cari<FASE>(k, nb0, nb1, nb2, nk0, nk1, nk2, q0, q1, q2, f0, f1, f2, g0, g1, g2, terbaik, hasil);
      if (FASE == 1) terbaik = r2;
      else jumlah += r2;
    }
    return FASE == 1 ? terbaik : jumlah;
  }
}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  Papan hasil;
  if (n < 1 || n > 12) return hasil;  // di luar ukuran yang didukung tata letak
  u64 f0 = 0, f1 = 0, f2 = 0, g0 = 0, g1 = 0, g2 = 0;  // sel bebas: tata letak baris (f) dan kolom (g)
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      if (grid[r][c] != 'W') {
        int pb = posisiBaris(r, c), pk = posisiKolom(r, c);
        u64 mb = 1ull << (pb & 63), mk = 1ull << (pk & 63);
        if (pb < 64) f0 |= mb; else if (pb < 128) f1 |= mb; else f2 |= mb;
        if (pk < 64) g0 |= mk; else if (pk < 128) g1 |= mk; else g2 |= mk;
      }
  if ((f0 | f1 | f2) == 0) {  // tidak terjadi untuk W <= N*N - 1, tetapi dijaga: satu papan tanpa ratu
    simpanPapan(&hasil, 0, 0, 0, 0);
    return hasil;
  }
  int M = cari<1>(0, f0, f1, f2, g0, g1, g2, 0, 0, 0, f0, f1, f2, g0, g1, g2, 0, nullptr);
  int B = cari<2>(0, f0, f1, f2, g0, g1, g2, 0, 0, 0, f0, f1, f2, g0, g1, g2, M, nullptr);
  hasil.reserve((size_t)B);
  cari<2>(0, f0, f1, f2, g0, g1, g2, 0, 0, 0, f0, f1, f2, g0, g1, g2, M, &hasil);
  return hasil;
}
