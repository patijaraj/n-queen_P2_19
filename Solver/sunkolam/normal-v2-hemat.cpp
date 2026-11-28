// Solver N-Queens kasus Normal v2, varian HEMAT: simetri 8 arah, hitung dulu, pesan tempat yang pas, baru isi.
#include "nqueens.h"

// IDE. Setiap solusi punya 8 bayangan (diputar 0/90/180/270 derajat, masing-masing bisa dicerminkan), dan semuanya juga
// solusi. Pencarian hanya mencari SATU wakil dari setiap kelompok bayangan, lalu menuliskan semua bayangan wakil itu.
// Wakil dipilih lewat "jarak ke sudut" ratu-ratu di tepi papan. Ada 8 jarak:
//   ratu baris 0 di kolom a      -> a dan n-1-a      ratu kolom 0 di baris c     -> c dan n-1-c
//   ratu baris n-1 di kolom b    -> b dan n-1-b      ratu kolom n-1 di baris d   -> d dan n-1-d
// Setiap bayangan memindahkan salah satu jarak itu ke posisi "baris 0, diukur dari kiri". Wakil = bayangan yang a-nya
// paling kecil di antara kedelapan jarak. Syarat ini dipakai untuk memangkas pencarian:
//   - a = 0 (ada ratu di sudut (0,0)): kasus SUDUT, lihat jalankan().
//   - a >= 1: ratu kolom 0 dan kolom n-1 hanya boleh di baris a..n-1-a, ratu baris n-1 hanya di kolom a..n-1-a.
// Dibanding cermin kiri-kanan saja (normal-cepat), banyak percobaan di N = 12 turun dari 421 ribu ke 196 ribu.
//
// PENYIMPANAN SEMENTARA. Kolom ratu baris 0..n-1 disimpan di satu angka 64-bit `jalur`, 4 bit per baris, baris 0 di
// bagian paling kiri (contoh n = 4, kolom 1,3,0,2 -> 0x1302). Dua solusi dibandingkan secara leksikografis cukup dengan
// membandingkan angkanya. Semua data pencarian lewat argumen fungsi (tidak ada struct/array), jadi pencarian tidak
// menulis satu byte pun ke memori; yang ditulis hanya daftar solusi yang dikembalikan.
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// Menambahkan satu solusi (dalam bentuk jalur) ke hasil sebagai vector<int> berisi tepat n angka.
// noinline: dipanggil dari banyak tempat; kode pembuatan vector tidak perlu disalin ke tempat-tempat itu.
__attribute__((noinline)) void keluarkan(Hasil* hasil, int n, u64 t) {
  hasil->emplace_back();                          // vector<int> kosong dulu: emplace_back(n) menerima n lewat referensi,
  hasil->back().resize(n);                        // sehingga n ditulis ke stack (4 B per test); resize(n) = n angka 0
  int* v = hasil->back().data();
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

// Dipanggil untuk setiap solusi P yang memenuhi syarat wakil. Menghitung 8 bayangannya; kalau ada bayangan lain yang
// juga memenuhi syarat wakil dan lebih kecil, P dilewati (bayangan itu sendiri ditemukan pencarian). Selain itu semua
// bayangan yang berbeda dituliskan. Hasilnya = banyak solusi yang dituliskan (0, 2, 4, atau 8).
// noinline + dua pemanggil (cari dan kasus n = 1 di jalankan): optimizer WASM (Binaryen) selalu menyalin fungsi
// yang hanya punya satu pemanggil, dan cari() yang membengkak terukur lebih lambat.
__attribute__((noinline)) unsigned daun(Hasil* hasil, int n, u64 P) {
  if (n == 1) {                                   // papan 1x1: kedelapan bayangannya sama
    if (hasil != nullptr) keluarkan(hasil, n, P);
    return 1;
  }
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
  u64 H = K - P;        // cermin kiri-kanan: kolom c -> n-1-c (tidak ada pinjaman karena tiap 4 bit <= n-1)
  u64 R180 = K - V;     // putar 180 derajat = cermin atas-bawah lalu kiri-kanan
  u64 T = Q;            // cermin diagonal utama: (r, c) -> (c, r)
  u64 R90 = K - Q;      // putar 90 derajat searah jarum jam: (r, c) -> (c, n-1-r)
  u64 R270 = W;         // putar 270 derajat: (r, c) -> (n-1-c, r)
  u64 AT = K - W;       // cermin diagonal kedua: (r, c) -> (n-1-c, n-1-r)
  if (a > 0) {          // bukan sudut: bayangan dengan ratu baris 0 juga di kolom a ikut memenuhi syarat wakil
    if ((V >> atas) == (u64)a && V < P) return 0;
    if ((R180 >> atas) == (u64)a && R180 < P) return 0;
    if ((T >> atas) == (u64)a && T < P) return 0;
    if ((R90 >> atas) == (u64)a && R90 < P) return 0;
    if ((R270 >> atas) == (u64)a && R270 < P) return 0;
    if ((AT >> atas) == (u64)a && AT < P) return 0;
  }
  // Banyak bayangan berbeda: 2 kalau P tetap sama setelah diputar 90 derajat, 4 kalau sama setelah diputar 180, selain itu 8.
  unsigned k = R90 == P ? 2 : (R180 == P ? 4 : 8);
  if (hasil == nullptr) return k;                 // lintasan hitung: tidak menulis apa pun
  keluarkan(hasil, n, P);
  keluarkan(hasil, n, H);
  if (k == 2) return k;
  keluarkan(hasil, n, T);
  keluarkan(hasil, n, R90);
  if (k == 4) return k;
  keluarkan(hasil, n, R180);
  keluarkan(hasil, n, V);
  keluarkan(hasil, n, R270);
  keluarkan(hasil, n, AT);
  return k;
}

// Backtracking baris demi baris dengan bitmask. Baris r punya kolom kandidat `bebas` (pemanggil menjamin tidak kosong).
//   kol / ka / ki : bit c = 1 jika (r, c) diserang lewat kolom / diagonal turun ke kanan / diagonal turun ke kiri
//   jalur         : kolom ratu baris 0..r-1
//   larang, barisLarang : kolom `larang` tidak boleh dipakai baris yang bitnya 1 di `barisLarang` (syarat wakil)
//   b2            : bukan sudut: baris n-1-a, batas terakhir ratu kolom 0 dan n-1; sudut: -1 (tidak dipakai)
//   tengah        : kolom yang boleh dipakai baris terakhir
// Hasilnya = banyak solusi yang ditemukan di bawah simpul ini (termasuk bayangannya).
unsigned cari(Hasil* hasil, int n, unsigned penuh, unsigned larang, unsigned barisLarang, unsigned tengah, int b2,
              int r, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
  unsigned jumlah = 0;
  do {
    unsigned bit = bebas & (0u - bebas);          // kandidat terkecil (bit 1 paling kanan)
    bebas ^= bit;                                 // coret dari daftar
    u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);   // tambahkan kolom baris r ke jalur
    unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
    int r1 = r + 1;
    unsigned calon = penuh & ~(kol2 | ka2 | ki2);       // kandidat baris berikutnya
    if ((barisLarang >> r1) & 1u) calon &= ~larang;
    if (r1 == b2) {                               // ratu kolom 0 dan n-1 harus sudah/sedang dipasang di baris <= b2
      unsigned dipakai = kol2 & larang;
      if (dipakai == 0) continue;                 // keduanya belum: baris b2 hanya muat satu, jadi buntu
      if (dipakai != larang) calon &= larang;     // baru satu: baris b2 wajib memakai kolom sisi yang lain
    }
    if (r1 == n - 1) {                            // baris berikutnya baris terakhir: paling banyak satu kolom tersisa
      calon &= tengah;
      if (calon != 0) jumlah += daun(hasil, n, (j2 << 4) | (u64)__builtin_ctz(calon));
    } else if (calon != 0) {                      // kosong = jalan buntu, tidak perlu turun
      jumlah += cari(hasil, n, penuh, larang, barisLarang, tengah, b2, r1, calon, kol2, ka2, ki2, j2);
    }
  } while (bebas != 0);
  return jumlah;
}

// Menjalankan seluruh pencarian. hasil == nullptr: hanya menghitung. Hasilnya = banyak semua solusi.
unsigned jalankan(Hasil* hasil, int n) {
  if (n == 1) return daun(hasil, 1, 0);
  unsigned penuh = (1u << n) - 1, jumlah = 0;
  // 1) SUDUT: ratu (0,0). Bayangan yang masih punya ratu di (0,0) hanya dirinya dan cermin diagonal utamanya, jadi cukup
  //    pilih yang ratu baris 1-nya (kolom k) lebih kiri daripada baris ratu kolom 1: kolom 1 dilarang di baris 2..k-1.
  //    k = 1 diserang diagonal (0,0); k = n-1 tidak mungkin (ratu kolom 1 harus di baris > n-1).
  for (int k = 2; k <= n - 2; ++k) {
    unsigned barisLarang = ((1u << k) - 1) & ~3u;            // baris 2..k-1
    jumlah += cari(hasil, n, penuh, 2u, barisLarang, penuh, -1, 1, 1u << k, 1u, 2u, 0u, 0);
  }
  // 2) BUKAN SUDUT: ratu baris 0 di kolom a. Syarat wakil: a < n-1-a (a = n-1-a berarti semua ratu tepi di tengah,
  //    sehingga ratu baris 0 dan baris n-1 sekolom: mustahil).
  unsigned sisi = 1u | (1u << (n - 1));                     // kolom 0 dan kolom n-1
  for (int a = 1; a < n - 1 - a; ++a) {
    unsigned barisLarang = ((1u << a) - 1) & ~1u;            // baris 1..a-1 tidak boleh memakai kolom sisi
    unsigned tengah = ((1u << (n - a)) - 1) & ~((1u << a) - 1);   // baris terakhir hanya kolom a..n-1-a
    jumlah += cari(hasil, n, penuh, sisi, barisLarang, tengah, n - 1 - a, 0, 1u << a, 0u, 0u, 0u, 0);
  }
  return jumlah;
}

std::vector<std::vector<int>> solveNQueens(int n) {
  Hasil hasil;
  if (n < 1 || n > 16) return hasil;              // di luar ukuran yang didukung (4 bit per kolom)
  hasil.reserve(jalankan(nullptr, n));            // lintasan 1: hanya menghitung, lalu pesan tempat tepat sebanyak itu
  jalankan(&hasil, n);                            // lintasan 2: isi solusinya
  return hasil;                                   // dikembalikan tanpa disalin
}
