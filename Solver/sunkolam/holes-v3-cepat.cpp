// Solver N-Queens kasus Holes v3, varian CEPAT (untuk papan Fastest): hibrida tiga mesin pencarian.
#include "nqueens.h"

// IDE. Lubang hanya melarang ratu berdiri di sel itu; serangan menembusnya. Tiga cara mencari semua solusi:
//   1) MESIN SIMETRI (lubang sedikit): bangkitkan semua solusi papan kosong dengan simetri 8 arah (mesin Normal v3), lalu
//      tulis hanya bayangan yang tidak menaruh ratu di lubang. Satu tabel `hidup` (dibuat sekali per panggilan) memberi
//      mask 8 bit bayangan yang sah untuk setiap sel, jadi kedelapan bayangan dicek sekaligus dalam satu lintasan.
//   2) PENCARIAN LANGSUNG (lubang banyak, n <= 11; juga semua papan n = 13..16): backtracking baris demi baris; lubang dicoret dari kandidat setiap baris.
//      Template pada N dan baris (seperti mesin v3) sehingga seluruh pencarian menjadi loop bersarang.
//   3) PENCARIAN MRV (lubang banyak, n = 12): baris berikutnya dipilih yang kandidatnya paling sedikit (most-constrained
//      first), kolom yang tidak punya calon memangkas, kolom dengan tepat satu calon langsung dipasang.
// Ketiganya menghasilkan himpunan solusi yang sama; aturan pilih di solveHoles() hanya soal waktu (diukur, lihat rencana).

typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// ======================================= Mesin 1: simetri 8 arah + mask bayangan =======================================
// Struktur pencarian sama dengan normal-v3-cepat.cpp (penjelasan lengkap ada di sana dan di rencana-normal-v3.md). Bedanya:
// daun() menghitung mask bayangan sah dari tabel hidup, dan nilai A yang ratu baris 0-nya sudah mematikan semua bayangan
// dilewati.
struct DataLubang {
  Hasil* hasil;                 // vector tujuan
  unsigned char hidup[16][16];  // hidup[r][c] bit k = 1: ratu wakil di (r, c) tidak membuat bayangan k berdiri di lubang
};
// Nomor bayangan k (sel wakil (r, c) dipetakan ke sel papan bayangan):
//   0 P (r, c)   1 H (r, n-1-c)   2 V (n-1-r, c)   3 R180 (n-1-r, n-1-c)
//   4 T (c, r)   5 R90 (c, n-1-r) 6 R270 (n-1-c, r) 7 AT (n-1-c, n-1-r)

// Menambahkan satu solusi (dalam bentuk jalur 4 bit per baris, baris 0 paling kiri) ke hasil sebagai vector<int>.
// noinline: dipanggil dari 8 tempat di daun(); kode pembuatan vector cukup ada sekali.
template <int N>
__attribute__((noinline)) void keluarkan(Hasil* hasil, u64 t) {
  hasil->emplace_back(N);
  int* v = hasil->back().data();
  for (int r = N - 1; r >= 0; --r) {              // 4 bit paling kanan = baris terakhir
    v[r] = (int)(t & 15u);
    t >>= 4;
  }
}

// Membalik urutan baris jalur: baris r menjadi baris N-1-r (cermin atas-bawah).
template <int N>
u64 balikBaris(u64 P) {
  u64 t = 0;
  for (int r = 0; r < N; ++r) {
    t = (t << 4) | (P & 15u);
    P >>= 4;
  }
  return t;
}

// Dipanggil untuk setiap papan penuh P yang lolos syarat wakil di pencarian.
// 1) m = AND hidup[r][kolom ratu baris r] untuk semua baris: bit k = 1 jika bayangan k tidak kena lubang. m = 0 -> selesai.
// 2) Seri: kalau ada bayangan lain yang ratu baris 0-nya juga di kolom A dan lebih kecil, P bukan wakil (bayangan itu
//    sendiri ditemukan pencarian) dan dilewati.
// 3) Tulis bayangan berbeda yang bit-nya 1 di m.
// noinline + dua pemanggil per Wakil<N, A>: kalau disalin ke cari(), setiap simpul lebih lambat.
template <int N>
__attribute__((noinline)) void daun(DataLubang* d, u64 P) {
  unsigned m = 0xFFu;
  {
    u64 t = P;
    for (int r = N - 1; r >= 0; --r, t >>= 4) m &= d->hidup[r][t & 15u];
  }
  if (m == 0) return;
  const int atas = 4 * (N - 1);                   // posisi 4 bit milik baris 0
  u64 a = P >> atas;                              // kolom ratu baris 0
  u64 K = 0;                                      // angka N-1 di setiap baris: N-1-x untuk semua baris = K - P
  for (int r = 0; r < N; ++r) K = (K << 4) | (u64)(N - 1);
  u64 Q = 0;                                      // Q = "baris ratu di kolom c" untuk c = 0..N-1 (P dibaca per kolom)
  for (int r = 0; r < N; ++r) {
    int c = (int)((P >> (4 * (N - 1 - r))) & 15u);
    Q |= (u64)r << (4 * (N - 1 - c));
  }
  u64 V = balikBaris<N>(P), W = balikBaris<N>(Q);
  u64 H = K - P;        // cermin kiri-kanan (tidak ada pinjaman karena tiap 4 bit <= N-1)
  u64 R180 = K - V;     // putar 180 derajat
  u64 T = Q;            // cermin diagonal utama
  u64 R90 = K - Q;      // putar 90 derajat searah jarum jam
  u64 R270 = W;         // putar 270 derajat
  u64 AT = K - W;       // cermin diagonal kedua
  if ((H >> atas) == a && H < P) return;
  if ((V >> atas) == a && V < P) return;
  if ((R180 >> atas) == a && R180 < P) return;
  if ((T >> atas) == a && T < P) return;
  if ((R90 >> atas) == a && R90 < P) return;
  if ((R270 >> atas) == a && R270 < P) return;
  if ((AT >> atas) == a && AT < P) return;
  // Banyak bayangan berbeda: 2 kalau P tetap sama setelah diputar 90 derajat, 4 kalau sama setelah diputar 180, selain
  // itu 8. Bayangan yang papannya sama punya bit m yang sama, jadi cukup cek bit wakilnya.
  Hasil* hasil = d->hasil;
  if (m & 1u) keluarkan<N>(hasil, P);
  if (m & 2u) keluarkan<N>(hasil, H);
  if (R90 == P) return;
  if (m & 16u) keluarkan<N>(hasil, T);
  if (m & 32u) keluarkan<N>(hasil, R90);
  if (R180 == P) return;
  if (m & 8u) keluarkan<N>(hasil, R180);
  if (m & 4u) keluarkan<N>(hasil, V);
  if (m & 64u) keluarkan<N>(hasil, R270);
  if (m & 128u) keluarkan<N>(hasil, AT);
}

// Pencarian untuk papan N x N dengan ratu baris 0 di kolom A (1 <= A <= (N-1)/2). Semua mask di bawah konstanta.
template <int N, int A>
struct Wakil {
  static constexpr unsigned penuh = (1u << N) - 1;
  static constexpr unsigned sisi = 1u | (1u << (N - 1));                                   // kolom 0 dan N-1
  static constexpr unsigned barisTengah = ((1u << (N - 1 - A)) - 1) & ~((2u << A) - 1);    // bit r: baris A+1..N-2-A
  static constexpr unsigned zona = ((2u << A) - 1) | (penuh & ~((1u << (N - 1 - A)) - 1)); // kolom 0..A, N-1-A..N-1

  // Baris R punya kolom kandidat `bebas` (tidak kosong). kol/ka/ki: kolom dan dua diagonal yang diserang; jalur: kolom
  // ratu baris 0..R-1. cari<R> memanggil cari<R+1> (fungsi lain, bukan rekursi).
  template <int R>
  static void cari(DataLubang* d, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr int r1 = R + 1;
    constexpr unsigned izin = ((barisTengah >> r1) & 1u) ? (penuh & ~sisi) : penuh;   // kolom yang boleh di baris r1
    if constexpr (r1 == N - 2) {
      // Anak = baris N-2: tinggal dua kolom kosong x < y, dua kemungkinan dicek dengan operasi bit.
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = izin & ~(kol2 | ka2 | ki2);
        unsigned kosong = penuh & ~kol2;
        unsigned x = kosong & (0u - kosong), y = kosong ^ x;
        unsigned ok1 = ((calon & x) != 0) & ((zona & y & ~(((ka2 | x) << 1) | ((ki2 | x) >> 1))) != 0);
        unsigned ok2 = ((calon & y) != 0) & ((zona & x & ~(((ka2 | y) << 1) | ((ki2 | y) >> 1))) != 0);
        if ((ok1 | ok2) != 0) {
          u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
          u64 cx = (u64)__builtin_ctz(x), cy = (u64)__builtin_ctz(y);
          if (ok1) daun<N>(d, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) daun<N>(d, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int jarak = N - 1 - r1;               // jarak baris r1 ke baris terakhir (>= 2)
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = izin & ~(kol2 | ka2 | ki2);
        if (calon == 0) continue;                     // jalan buntu
        if ((zona & ~(kol2 | (ka2 << jarak) | (ki2 >> jarak))) == 0) continue;   // zona baris terakhir habis
        cari<r1>(d, calon, kol2, ka2, ki2, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    }
  }
};

// Menjalankan pencarian untuk A, A+1, ..., (N-1)/2. A dilewati kalau ratu (0, A) sudah membuat semua bayangan kena lubang.
template <int N, int A>
void jalankanDari(DataLubang* d) {
  if constexpr (A <= (N - 1) / 2) {
    if (d->hidup[0][A] != 0) Wakil<N, A>::template cari<0>(d, 1u << A, 0u, 0u, 0u, 0);
    jalankanDari<N, A + 1>(d);
  }
}

void enumerasi(DataLubang* d, int n) {            // n = 4..12 (n >= 13 memakai mesin 2)
  switch (n) {
    case 4: jalankanDari<4, 1>(d); break;
    case 5: jalankanDari<5, 1>(d); break;
    case 6: jalankanDari<6, 1>(d); break;
    case 7: jalankanDari<7, 1>(d); break;
    case 8: jalankanDari<8, 1>(d); break;
    case 9: jalankanDari<9, 1>(d); break;
    case 10: jalankanDari<10, 1>(d); break;
    case 11: jalankanDari<11, 1>(d); break;
    case 12: jalankanDari<12, 1>(d); break;
    default: break;
  }
}

// =============================== Mesin 2: pencarian langsung baris demi baris (template) ===============================
// Papan boleh dicari dalam salah satu dari 4 ARAH (lihat solveHoles); solusinya diubah balik ke papan asli di simpanL().
struct DataL {
  Hasil* hasil;
  int arah;                  // 0 asli, 1 dibalik atas-bawah, 2 ditranspos, 3 ditranspos lalu dibalik atas-bawah
  unsigned boleh[16];        // boleh[i]: bit c = 1 jika sel (i, c) papan yang DICARI bukan lubang
};

// Menulis jalur (kolom ratu baris i papan yang dicari, 4 bit per baris, baris 0 paling kiri) sebagai solusi papan asli.
template <int N>
__attribute__((noinline)) void simpanL(DataL* d, u64 t) {
  d->hasil->emplace_back(N);
  int* v = d->hasil->back().data();
  const int arah = d->arah;
  for (int i = N - 1; i >= 0; --i, t >>= 4) {
    int k = (int)(t & 15u);                        // ratu di sel (i, k) papan yang dicari
    if (arah == 0) v[i] = k;                       // = sel asli (i, k)
    else if (arah == 1) v[N - 1 - i] = k;          // = sel asli (N-1-i, k)
    else if (arah == 2) v[k] = i;                  // = sel asli (k, i)
    else v[k] = N - 1 - i;                         // = sel asli (k, N-1-i)
  }
}

template <int N>
struct Langsung {
  static constexpr unsigned penuh = (1u << N) - 1;
  // Sama dengan Wakil::cari tanpa syarat wakil: kandidat baris r1 = boleh[r1] tanpa sel yang diserang. Cek dini: baris
  // terakhir harus masih punya sel bebas yang tidak diserang.
  template <int R>
  static void cari(DataL* d, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr int r1 = R + 1;
    if constexpr (r1 == N - 2) {
      const unsigned b2 = d->boleh[N - 2], b1 = d->boleh[N - 1];
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = b2 & ~(kol2 | ka2 | ki2);    // kandidat baris N-2
        unsigned kosong = penuh & ~kol2;              // dua kolom yang belum terpakai
        unsigned x = kosong & (0u - kosong), y = kosong ^ x;
        unsigned ok1 = ((calon & x) != 0) & ((b1 & y & ~(((ka2 | x) << 1) | ((ki2 | x) >> 1))) != 0);
        unsigned ok2 = ((calon & y) != 0) & ((b1 & x & ~(((ka2 | y) << 1) | ((ki2 | y) >> 1))) != 0);
        if ((ok1 | ok2) != 0) {
          u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
          u64 cx = (u64)__builtin_ctz(x), cy = (u64)__builtin_ctz(y);
          if (ok1) simpanL<N>(d, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) simpanL<N>(d, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int jarak = N - 1 - r1;
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = d->boleh[r1] & ~(kol2 | ka2 | ki2);
        if (calon == 0) continue;
        if ((d->boleh[N - 1] & ~(kol2 | (ka2 << jarak) | (ki2 >> jarak))) == 0) continue;
        cari<r1>(d, calon, kol2, ka2, ki2, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    }
  }
};

void langsung(DataL* d, int n) {                  // n = 4..16, boleh[0] tidak kosong
  switch (n) {
    case 4: Langsung<4>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 5: Langsung<5>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 6: Langsung<6>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 7: Langsung<7>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 8: Langsung<8>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 9: Langsung<9>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 10: Langsung<10>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 11: Langsung<11>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 12: Langsung<12>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 13: Langsung<13>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 14: Langsung<14>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 15: Langsung<15>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 16: Langsung<16>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    default: break;
  }
}

// ========================== Mesin 3: MRV (baris yang paling sedikit kandidatnya dicari dulu) ==========================
// Baris tidak lagi diisi berurutan, jadi diagonal disimpan ABSOLUT: d1 bit (r + c), d2 bit (c - r + N - 1). Kandidat baris
// j = boleh[j] tanpa kolom terpakai, tanpa d1 >> j, tanpa d2 >> (N-1-j). Jalur: kolom ratu baris r di bit 4r..4r+3.
struct DataM {
  Hasil* hasil;
  unsigned boleh[16];        // boleh[r]: bit c = 1 jika (r, c) bukan lubang
};

template <int N>
__attribute__((noinline)) void simpanM(DataM* d, u64 t) {
  d->hasil->emplace_back(N);
  int* v = d->hasil->back().data();
  for (int r = 0; r < N; ++r, t >>= 4) v[r] = (int)(t & 15u);
}

template <int N, int L>   // L = banyak baris yang belum terisi (>= 1); sisa = mask baris itu
struct Mrv {
  static constexpr unsigned penuh = (1u << N) - 1;
  static unsigned kand(const DataM* d, int j, unsigned kol, unsigned d1, unsigned d2) {
    return d->boleh[j] & ~(kol | (d1 >> j) | (d2 >> (N - 1 - j))) & penuh;
  }
  static void cari(DataM* d, unsigned sisa, unsigned kol, unsigned d1, unsigned d2, u64 jalur) {
    if constexpr (L == 1) {
      // Satu baris dan satu kolom tersisa: paling banyak satu kandidat.
      int j = __builtin_ctz(sisa);
      unsigned x = kand(d, j, kol, d1, d2);
      if (x) simpanM<N>(d, jalur | ((u64)__builtin_ctz(x) << (4 * j)));
    } else if constexpr (L == 2) {
      // Dua baris j1 < j2 dan dua kolom x < y: dua kemungkinan. Keduanya bentrok diagonal kalau j2 - j1 = y - x.
      int j1 = __builtin_ctz(sisa), j2 = 31 - __builtin_clz(sisa);
      unsigned bebasK = penuh & ~kol;
      unsigned x = bebasK & (0u - bebasK), y = bebasK ^ x;
      int cx = __builtin_ctz(x), cy = __builtin_ctz(y);
      if (j2 - j1 == cy - cx) return;
      unsigned a = kand(d, j1, kol, d1, d2), b = kand(d, j2, kol, d1, d2);
      if ((a & x) && (b & y)) simpanM<N>(d, jalur | ((u64)cx << (4 * j1)) | ((u64)cy << (4 * j2)));
      if ((a & y) && (b & x)) simpanM<N>(d, jalur | ((u64)cy << (4 * j1)) | ((u64)cx << (4 * j2)));
    } else {
      // Pindai L baris sisa (trip count konstanta, di-unroll compiler). Untuk setiap baris: kandidat x, lalu
      //   kunci = (banyak kandidat << 4) | j, minimum kunci = baris dengan kandidat paling sedikit (tanpa percabangan);
      //   satu/dua = kolom yang muncul di >= 1 / >= 2 baris (penghitung bit paralel).
      unsigned satu = 0, dua = 0, terbaik = ~0u, s = sisa;
      for (int i = 0; i < L; ++i) {
        int j = __builtin_ctz(s);
        s &= s - 1;
        unsigned x = kand(d, j, kol, d1, d2);
        unsigned kunci = ((unsigned)__builtin_popcount(x) << 4) | (unsigned)j;
        terbaik = kunci < terbaik ? kunci : terbaik;
        dua |= satu & x;
        satu |= x;
      }
      if ((terbaik >> 4) == 0) return;               // ada baris tanpa kandidat: buntu
      unsigned bebasK = penuh & ~kol;
      if (bebasK & ~satu) return;                    // ada kolom kosong yang tidak bisa diisi baris mana pun: buntu
      int bj = (int)(terbaik & 15u);
      unsigned bb;
      unsigned tunggal = bebasK & ~dua;              // kolom dengan tepat satu baris calon
      if ((terbaik >> 4) > 1 && tunggal != 0) {
        // Kolom itu harus diisi baris satu-satunya: satu cabang saja (lebih baik dari baris dengan >= 2 kandidat).
        bb = tunggal & (0u - tunggal);
        for (unsigned t = sisa;; t &= t - 1) {
          bj = __builtin_ctz(t);
          if (kand(d, bj, kol, d1, d2) & bb) break;
        }
      } else {
        bb = kand(d, bj, kol, d1, d2);
      }
      // Satu titik panggil untuk semua cabang: Binaryen menyatukan Mrv<N, L-1> ke sini (loop bersarang, tanpa panggilan).
      unsigned s2 = sisa & ~(1u << bj);
      do {
        unsigned bit = bb & (0u - bb);
        bb ^= bit;
        int c = __builtin_ctz(bit);
        Mrv<N, L - 1>::cari(d, s2, kol | bit, d1 | (1u << (bj + c)), d2 | (1u << (c - bj + N - 1)),
                            jalur | ((u64)c << (4 * bj)));
      } while (bb != 0);
    }
  }
};

void mrv(DataM* d, int n) {                       // n = 4..12 (n >= 13 memakai mesin 2)
  switch (n) {
    case 4: Mrv<4, 4>::cari(d, 0xFu, 0, 0, 0, 0); break;
    case 5: Mrv<5, 5>::cari(d, 0x1Fu, 0, 0, 0, 0); break;
    case 6: Mrv<6, 6>::cari(d, 0x3Fu, 0, 0, 0, 0); break;
    case 7: Mrv<7, 7>::cari(d, 0x7Fu, 0, 0, 0, 0); break;
    case 8: Mrv<8, 8>::cari(d, 0xFFu, 0, 0, 0, 0); break;
    case 9: Mrv<9, 9>::cari(d, 0x1FFu, 0, 0, 0, 0); break;
    case 10: Mrv<10, 10>::cari(d, 0x3FFu, 0, 0, 0, 0); break;
    case 11: Mrv<11, 11>::cari(d, 0x7FFu, 0, 0, 0, 0); break;
    case 12: Mrv<12, 12>::cari(d, 0xFFFu, 0, 0, 0, 0); break;
    default: break;
  }
}

// ============================================== Pintu masuk dan aturan pilih ==============================================
// Membalik urutan n bit terbawah: bit c menjadi bit n-1-c (cermin kiri-kanan satu baris).
unsigned balikBit(unsigned x, int n) {
  unsigned y = 0;
  for (int i = 0; i < n; ++i, x >>= 1) y = (y << 1) | (x & 1u);
  return y;
}

// Aturan pilih mesin (diukur di 234 papan silang N = 8..12, H = 0..48; rencana-holes-v3.md bagian 3):
//   lubang <= 2n - 3                     -> mesin 1 (simetri)
//   n >= 12 dan 2n + 2 <= lubang < 10n/3 -> mesin 3 (MRV)
//   selain itu                           -> mesin 2 (langsung)
//   n = 13..16 (di luar N kompetisi 4..12) selalu mesin 2.
// PAKSA (untuk uji dan bench): 1/2/3 = selalu mesin itu; 0 = aturan di atas.
#ifndef PAKSA
#define PAKSA 0
#endif

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  Hasil hasil;
  if (n < 1 || n > 16 || (int)grid.size() != n) return hasil;   // di luar ukuran yang didukung
  const unsigned penuh = (1u << n) - 1;
  unsigned lb[16], lk[16];        // bit c dari lb[r] = bit r dari lk[c] = 1 jika (r, c) lubang
  for (int c = 0; c < n; ++c) lk[c] = 0;
  int lubang = 0;
  unsigned batas = 1;             // batas atas banyak solusi: hasil kali banyak sel bebas per baris (maks 2^16)
  for (int r = 0; r < n; ++r) {
    if ((int)grid[r].size() != n) return hasil;
    unsigned m = 0;
    for (int c = 0; c < n; ++c)
      if (grid[r][c] == 'H') {
        m |= 1u << c;
        lk[c] |= 1u << r;
      }
    lb[r] = m;
    lubang += __builtin_popcount(m);
    if (batas < 65536u) batas *= (unsigned)__builtin_popcount(penuh & ~m);
  }
  if (batas == 0) return hasil;                    // ada baris penuh lubang: tidak ada solusi
  for (int c = 0; c < n; ++c)
    if (lk[c] == penuh) return hasil;              // ada kolom penuh lubang: tidak ada solusi
  // Pesan tempat dengan batas atas: bagian yang tidak terpakai tidak pernah ditulis.
  hasil.reserve(batas < 65536u ? batas : 65536u);
  if (n == 1) {                                    // papan 1x1 tanpa lubang
    hasil.emplace_back(1);
    return hasil;
  }
  if (n < 4) return hasil;                         // n = 2, 3: tidak ada solusi

  int mesin = PAKSA;
  if (mesin == 0) mesin = lubang <= 2 * n - 3 ? 1 : (n >= 12 && lubang >= 2 * n + 2 && 3 * lubang < 10 * n) ? 3 : 2;
  if (n > 12) mesin = 2;                           // n 13..16 (di luar kompetisi): hanya mesin 2, supaya kode tidak membengkak

  if (mesin == 1) {
    DataLubang d;
    d.hasil = &hasil;
    for (int r = 0; r < n; ++r) {
      unsigned s[8];   // s[k]: bit c = 1 jika ratu wakil di (r, c) tidak membuat bayangan k berdiri di lubang
      s[0] = ~lb[r];                         // P:    (r, c)
      s[1] = ~balikBit(lb[r], n);            // H:    (r, n-1-c)
      s[2] = ~lb[n - 1 - r];                 // V:    (n-1-r, c)
      s[3] = ~balikBit(lb[n - 1 - r], n);    // R180: (n-1-r, n-1-c)
      s[4] = ~lk[r];                         // T:    (c, r)       lubang jika bit r dari lb[c] = bit c dari lk[r]
      s[5] = ~lk[n - 1 - r];                 // R90:  (c, n-1-r)
      s[6] = ~balikBit(lk[r], n);            // R270: (n-1-c, r)
      s[7] = ~balikBit(lk[n - 1 - r], n);    // AT:   (n-1-c, n-1-r)
      for (int c = 0; c < n; ++c) {
        unsigned h = 0;
        for (int k = 0; k < 8; ++k) h |= ((s[k] >> c) & 1u) << k;
        d.hidup[r][c] = (unsigned char)h;
      }
    }
    enumerasi(&d, n);
  } else if (mesin == 3) {
    DataM d;
    d.hasil = &hasil;
    for (int r = 0; r < n; ++r) d.boleh[r] = penuh & ~lb[r];
    mrv(&d, n);
  } else {
    // Pilih arah: lubang di baris-baris awal memangkas paling banyak, jadi pilih arah dengan skor terbesar,
    // skor = jumlah (banyak lubang di baris i papan yang dicari) * (n - i).
    int skor[4] = {0, 0, 0, 0};
    for (int q = 0; q < n; ++q) {
      int hb = __builtin_popcount(lb[q]), hk = __builtin_popcount(lk[q]);
      skor[0] += hb * (n - q);                     // asli: baris q dicari di urutan ke-q
      skor[1] += hb * (q + 1);                     // dibalik: baris q dicari di urutan ke-(n-1-q)
      skor[2] += hk * (n - q);                     // ditranspos: kolom q menjadi baris q
      skor[3] += hk * (q + 1);                     // ditranspos lalu dibalik: kolom q menjadi baris n-1-q
    }
    DataL d;
    d.hasil = &hasil;
    d.arah = 0;
    for (int a = 1; a < 4; ++a)
      if (skor[a] > skor[d.arah]) d.arah = a;
    for (int i = 0; i < n; ++i) {
      unsigned m = d.arah == 0 ? lb[i] : d.arah == 1 ? lb[n - 1 - i] : d.arah == 2 ? lk[i] : lk[n - 1 - i];
      d.boleh[i] = penuh & ~m;
    }
    langsung(&d, n);
  }
  return hasil;
}
