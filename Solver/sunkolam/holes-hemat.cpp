// Solver N-Queens kasus Holes v2, varian HEMAT (untuk papan Lightest): hibrida dua mesin, tanpa struct/array, reserve tepat.
#include "nqueens.h"

// IDE. Lubang hanya melarang ratu berdiri di sel itu; serangan menembusnya. Ada dua cara mencari semua solusi:
//   1) MESIN SIMETRI: bangkitkan SEMUA solusi N-Queens tanpa lubang dengan simetri 8 arah (mesin Normal v2), lalu
//      tuliskan hanya bayangan yang tidak menaruh ratu di lubang. Biayanya hampir tetap, berapa pun lubangnya.
//   2) PENCARIAN LANGSUNG: backtracking baris demi baris; lubang dicoret dari kandidat setiap baris. Makin banyak lubang,
//      makin kecil pohonnya.
// Papan dengan lubang sedikit memakai mesin 1, papan dengan lubang banyak memakai mesin 2 (aturan di jalankan()).
// HEMAT: semua data pencarian lewat argumen fungsi (tidak ada struct/array), jadi pencarian tidak menulis satu byte pun ke
// memori. Solusi dihitung dulu, lalu tempat hasil dipesan tepat sebanyak itu, lalu solusi dituliskan (2 lintasan).
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// ===================================== Mesin 1: simetri 8 arah + saring lubang =====================================
// Sama dengan normal-v2-cepat.cpp, ditambah papan lubang L0..L3 yang diteruskan sampai daun.
// Papan lubang: 16 bit per baris; baris r ada di bit 16*(r%4) .. 16*(r%4)+15 dari L[r/4] (L0 = baris 0..3, dst.).
// Jalur: kolom ratu baris 0..n-1 dalam satu angka 64-bit, 4 bit per baris, baris 0 paling kiri.

// Menambahkan satu solusi (jalur t) ke hasil sebagai vector<int> berisi tepat n angka.
// emplace_back() tanpa argumen lalu resize(n): emplace_back(n) menerima n lewat referensi sehingga n ditulis ke stack.
__attribute__((noinline)) void keluarkan(Hasil* hasil, int n, u64 t) {
  hasil->emplace_back();
  std::vector<int>& v = hasil->back();
  v.resize(n);
  for (int r = n - 1; r >= 0; --r) {              // 4 bit paling kanan = baris terakhir
    v[r] = (int)(t & 15u);
    t >>= 4;
  }
}

// Membalik urutan baris jalur: baris r menjadi baris n-1-r (cermin atas-bawah).
u64 balikBaris(int n, u64 P) {
  u64 t = 0;
  for (int r = 0; r < n; ++r) {
    t = (t << 4) | (P & 15u);
    P >>= 4;
  }
  return t;
}

// true jika solusi X tidak menaruh satu ratu pun di lubang.
bool lolos(int n, u64 X, u64 L0, u64 L1, u64 L2, u64 L3) {
  if ((L0 | L1 | L2 | L3) == 0) return true;      // tanpa lubang: semua lolos
  for (int r = n - 1; r >= 0; --r) {              // dari baris terakhir (4 bit paling kanan)
    unsigned c = (unsigned)(X & 15u);
    X >>= 4;
    u64 w = r < 4 ? L0 : (r < 8 ? L1 : (r < 12 ? L2 : L3));
    if ((w >> (16 * (r & 3) + c)) & 1u) return false;   // ratu baris r di lubang
  }
  return true;
}

// Menuliskan X kalau lolos saringan. Hasilnya 1 kalau X dihitung, 0 kalau tidak.
unsigned tulis(Hasil* hasil, int n, u64 X, u64 L0, u64 L1, u64 L2, u64 L3) {
  if (!lolos(n, X, L0, L1, L2, L3)) return 0;
  if (hasil != nullptr) keluarkan(hasil, n, X);
  return 1;
}

// Dipanggil untuk setiap solusi P yang memenuhi syarat wakil (penjelasan lengkap: normal-v2-cepat.cpp). Kalau ada bayangan
// lain yang juga memenuhi syarat wakil dan lebih kecil, P dilewati. Selain itu setiap bayangan berbeda yang lolos saringan
// lubang dituliskan. Hasilnya = banyak solusi yang dituliskan.
// noinline + dua pemanggil (cariSimetri dan kasus n = 1): Binaryen selalu menyalin fungsi yang hanya punya satu pemanggil.
__attribute__((noinline)) unsigned daun(Hasil* hasil, int n, u64 P, u64 L0, u64 L1, u64 L2, u64 L3) {
  if (n == 1) return tulis(hasil, n, P, L0, L1, L2, L3);   // papan 1x1: kedelapan bayangannya sama
  int atas = 4 * (n - 1);                         // posisi 4 bit milik baris 0
  int a = (int)(P >> atas);                       // kolom ratu baris 0
  u64 K = 0;                                      // angka n-1 di setiap baris: n-1-x untuk semua baris = K - P
  for (int r = 0; r < n; ++r) K = (K << 4) | (u64)(n - 1);
  u64 Q = 0;                                      // Q = "baris ratu di kolom c" untuk c = 0..n-1 (P dibaca per kolom)
  for (int r = 0; r < n; ++r) {
    int c = (int)((P >> (4 * (n - 1 - r))) & 15u);
    Q |= (u64)r << (4 * (n - 1 - c));
  }
  u64 V = balikBaris(n, P), W = balikBaris(n, Q);
  u64 H = K - P;        // cermin kiri-kanan
  u64 R180 = K - V;     // putar 180 derajat
  u64 T = Q;            // cermin diagonal utama
  u64 R90 = K - Q;      // putar 90 derajat
  u64 R270 = W;         // putar 270 derajat
  u64 AT = K - W;       // cermin diagonal kedua
  if (a > 0) {          // bukan sudut: bayangan dengan ratu baris 0 juga di kolom a ikut memenuhi syarat wakil
    if ((V >> atas) == (u64)a && V < P) return 0;
    if ((R180 >> atas) == (u64)a && R180 < P) return 0;
    if ((T >> atas) == (u64)a && T < P) return 0;
    if ((R90 >> atas) == (u64)a && R90 < P) return 0;
    if ((R270 >> atas) == (u64)a && R270 < P) return 0;
    if ((AT >> atas) == (u64)a && AT < P) return 0;
  }
  // Banyak bayangan berbeda: 2 kalau P tetap sama setelah diputar 90 derajat, 4 kalau sama setelah diputar 180, selain itu 8.
  unsigned j = tulis(hasil, n, P, L0, L1, L2, L3) + tulis(hasil, n, H, L0, L1, L2, L3);
  if (R90 == P) return j;
  j += tulis(hasil, n, T, L0, L1, L2, L3) + tulis(hasil, n, R90, L0, L1, L2, L3);
  if (R180 == P) return j;
  j += tulis(hasil, n, R180, L0, L1, L2, L3) + tulis(hasil, n, V, L0, L1, L2, L3);
  j += tulis(hasil, n, R270, L0, L1, L2, L3) + tulis(hasil, n, AT, L0, L1, L2, L3);
  return j;
}

// Backtracking mesin simetri (sama dengan cari() di normal-v2-cepat.cpp; L0..L3 hanya diteruskan ke daun).
unsigned cariSimetri(Hasil* hasil, int n, unsigned penuh, unsigned larang, unsigned barisLarang, unsigned tengah, int b2,
                     int r, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur,
                     u64 L0, u64 L1, u64 L2, u64 L3) {
  unsigned jumlah = 0;
  do {
    unsigned bit = bebas & (0u - bebas);          // kandidat terkecil
    bebas ^= bit;
    u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
    unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
    int r1 = r + 1;
    unsigned calon = penuh & ~(kol2 | ka2 | ki2);       // kandidat baris berikutnya
    if ((barisLarang >> r1) & 1u) calon &= ~larang;
    if (r1 == b2) {                               // ratu kolom 0 dan n-1 harus sudah/sedang dipasang di baris <= b2
      unsigned dipakai = kol2 & larang;
      if (dipakai == 0) continue;
      if (dipakai != larang) calon &= larang;
    }
    if (r1 == n - 1) {                            // baris berikutnya baris terakhir: paling banyak satu kolom tersisa
      calon &= tengah;
      if (calon != 0) jumlah += daun(hasil, n, (j2 << 4) | (u64)__builtin_ctz(calon), L0, L1, L2, L3);
    } else if (calon != 0) {
      jumlah += cariSimetri(hasil, n, penuh, larang, barisLarang, tengah, b2, r1, calon, kol2, ka2, ki2, j2, L0, L1, L2, L3);
    }
  } while (bebas != 0);
  return jumlah;
}

// Seluruh mesin simetri (sama dengan jalankan() di normal-v2-cepat.cpp). Hasilnya = banyak solusi yang lolos saringan.
unsigned jalankanSimetri(Hasil* hasil, int n, u64 L0, u64 L1, u64 L2, u64 L3) {
  if (n == 1) return daun(hasil, 1, 0, L0, L1, L2, L3);
  unsigned penuh = (1u << n) - 1, jumlah = 0;
  for (int k = 2; k <= n - 2; ++k) {              // SUDUT: ratu (0,0), ratu baris 1 di kolom k
    unsigned barisLarang = ((1u << k) - 1) & ~3u;
    jumlah += cariSimetri(hasil, n, penuh, 2u, barisLarang, penuh, -1, 1, 1u << k, 1u, 2u, 0u, 0, L0, L1, L2, L3);
  }
  unsigned sisi = 1u | (1u << (n - 1));
  for (int a = 1; a < n - 1 - a; ++a) {           // BUKAN SUDUT: ratu baris 0 di kolom a
    unsigned barisLarang = ((1u << a) - 1) & ~1u;
    unsigned tengah = ((1u << (n - a)) - 1) & ~((1u << a) - 1);
    jumlah += cariSimetri(hasil, n, penuh, sisi, barisLarang, tengah, n - 1 - a, 0, 1u << a, 0u, 0u, 0u, 0, L0, L1, L2, L3);
  }
  return jumlah;
}

// ========================================= Mesin 2: pencarian langsung =========================================
// Kandidat baris berikutnya dibawa sebagai "antrean" di argumen: a0..a3 berisi mask boleh (bukan lubang) baris r+1, r+2, ...
// 16 bit per baris, baris r+1 di 16 bit terbawah a0. Turun satu baris = geser seluruh antrean 16 bit ke kanan.
// Hasilnya = banyak solusi di bawah simpul ini. hasil == nullptr: hanya menghitung.
unsigned cariLangsung(Hasil* hasil, int n, int r, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur,
                      u64 a0, u64 a1, u64 a2, u64 a3) {
  unsigned boleh1 = (unsigned)a0 & 0xFFFFu;       // kandidat (bukan lubang) baris r+1
  u64 b0 = (a0 >> 16) | (a1 << 48), b1 = (a1 >> 16) | (a2 << 48), b2 = (a2 >> 16) | (a3 << 48), b3 = a3 >> 16;
  int r1 = r + 1;
  unsigned jumlah = 0;
  do {
    unsigned bit = bebas & (0u - bebas);          // kandidat terkecil
    bebas ^= bit;
    u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
    unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
    unsigned calon = boleh1 & ~(kol2 | ka2 | ki2);      // kandidat baris berikutnya
    if (calon == 0) continue;                     // jalan buntu
    if (r1 == n - 1) {                            // baris berikutnya baris terakhir: tepat satu kolom tersisa
      ++jumlah;
      if (hasil != nullptr) keluarkan(hasil, n, (j2 << 4) | (u64)__builtin_ctz(calon));
    } else {
      jumlah += cariLangsung(hasil, n, r1, calon, kol2, ka2, ki2, j2, b0, b1, b2, b3);
    }
  } while (bebas != 0);
  return jumlah;
}

// Memilih mesin dan menjalankannya. Batas lubang untuk mesin simetri: lubang <= 7n/4 (n = 12: 21 lubang), diukur di bench
// (rencana v2 bagian 3.4). Hasilnya = banyak solusi.
unsigned jalankan(Hasil* hasil, int n, int lubang, u64 L0, u64 L1, u64 L2, u64 L3) {
  if (n == 1 || 4 * lubang <= 7 * n) return jalankanSimetri(hasil, n, L0, L1, L2, L3);
  // Papan sel bebas F = semua kolom di setiap baris, dikurangi lubang. Baris 0 = kandidat awal, sisanya antrean.
  u64 rep = 0x0001000100010001ull * ((1u << n) - 1);
  u64 F0 = rep & ~L0, F1 = rep & ~L1, F2 = rep & ~L2, F3 = rep & ~L3;
  unsigned bebas = (unsigned)F0 & 0xFFFFu;
  if (bebas == 0) return 0;                       // baris 0 penuh lubang
  return cariLangsung(hasil, n, 0, bebas, 0, 0, 0, 0,
                      (F0 >> 16) | (F1 << 48), (F1 >> 16) | (F2 << 48), (F2 >> 16) | (F3 << 48), F3 >> 16);
}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  Hasil hasil;
  if (n < 1 || n > 16 || (int)grid.size() != n) return hasil;   // di luar ukuran yang didukung
  u64 L0 = 0, L1 = 0, L2 = 0, L3 = 0;            // papan lubang
  int lubang = 0;
  for (int r = 0; r < n; ++r) {
    if ((int)grid[r].size() != n) return hasil;
    unsigned m = 0;                               // bit c = 1 jika (r, c) lubang
    for (int c = 0; c < n; ++c)
      if (grid[r][c] == 'H') m |= 1u << c;
    lubang += __builtin_popcount(m);
    u64 g = (u64)m << (16 * (r & 3));
    if (r < 4) L0 |= g; else if (r < 8) L1 |= g; else if (r < 12) L2 |= g; else L3 |= g;
  }
  hasil.reserve(jalankan(nullptr, n, lubang, L0, L1, L2, L3));   // lintasan 1: hitung, lalu pesan tempat yang pas
  jalankan(&hasil, n, lubang, L0, L1, L2, L3);                    // lintasan 2: isi solusinya
  return hasil;
}
