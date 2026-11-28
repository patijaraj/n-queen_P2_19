// Solver N-Queens kasus Pre-placed v3, varian CEPAT (untuk papan Fastest): dua mesin, dipilih dari besar pohonnya.
#include "nqueens.h"

// IDE. Ratu terkunci di (r, c) menyerang kolom c dan dua diagonalnya. Diagonal disimpan ABSOLUT sebagai nomor bit:
//   d1 = bit (r + c)          (diagonal "/" : r + c sama di sepanjang diagonal)
//   d2 = bit (c - r + n - 1)  (diagonal "\" : c - r sama di sepanjang diagonal)
// Sel (j, x) diserang kalau kolom x terpakai, bit (j + x) ada di d1, atau bit (x - j + n - 1) ada di d2. Jadi kandidat
// baris j = ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))). Dengan cara ini praproses ratu terkunci cukup O(P) (tiga OR per ratu),
// bukan O(n * P), dan pencarian hanya mengunjungi baris yang BELUM punya ratu.
//   MESIN 1 (papan ringan, batas atas solusi < 4096; semua papan dengan banyak ratu terkunci): backtracking pada baris
//     kosong saja, urut dari atas. Kodenya kecil; untuk papan seperti ini biaya tetap per panggilan lebih penting dari
//     kecepatan per simpul.
//   MESIN 2 (papan berat): backtracking baris demi baris dengan template pada N (seluruh rekursi menjadi loop bersarang),
//     cek dini baris terakhir, rumus tertutup untuk dua baris terakhir, dan papan dicari dalam salah satu dari 4 ARAH
//     (asli, dibalik atas-bawah, ditranspos, ditranspos lalu dibalik) yang memangkas pohon paling banyak.
// Kedua mesin menghasilkan himpunan solusi yang sama (semua penempatan sah yang memuat ratu terkunci); aturan pilih hanya
// soal waktu.
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// ============================================= Mesin 1: baris kosong saja =============================================
// Jalur = kolom ratu baris r di bit 4r..4r+3 (ratu terkunci sudah diisi sejak awal).
// noinline + dua pemanggil (cari1 dan papan yang semua barisnya terkunci): kode pembuatan vector cukup ada sekali.
__attribute__((noinline)) void keluarkan1(Hasil* hasil, int n, u64 t) {
  hasil->emplace_back(n);                         // vector<int> berisi n angka 0
  int* v = hasil->back().data();
  for (int r = 0; r < n; ++r, t >>= 4) v[r] = (int)(t & 15u);
}

// sisa: baris yang belum terisi (tidak kosong); kol, d1, d2: kolom dan diagonal yang sudah diserang.
void cari1(Hasil* hasil, int n, unsigned sisa, unsigned kol, unsigned d1, unsigned d2, u64 jalur) {
  int j = __builtin_ctz(sisa);                    // baris kosong teratas
  sisa &= sisa - 1;
  unsigned bebas = ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))) & ((1u << n) - 1);
  while (bebas != 0) {
    unsigned bit = bebas & (0u - bebas);          // kandidat terkecil
    bebas ^= bit;
    int c = __builtin_ctz(bit);
    u64 j2 = jalur | ((u64)c << (4 * j));
    if (sisa == 0) keluarkan1(hasil, n, j2);      // baris kosong terakhir terisi: satu solusi
    else cari1(hasil, n, sisa, kol | bit, d1 | (1u << (j + c)), d2 | (1u << (c - j + n - 1)), j2);
  }
}

// ===================================== Mesin 2: baris demi baris (template) + arah =====================================
// Sama dengan mesin 2 di holes-v3-cepat.cpp: boleh[] = kolom yang boleh di setiap baris papan yang DICARI.
struct Data2 {
  Hasil* hasil;
  int arah;                  // 0 asli, 1 dibalik atas-bawah, 2 ditranspos, 3 ditranspos lalu dibalik atas-bawah
  unsigned boleh[16];
};

// Jalur di mesin 2: 4 bit per baris, baris 0 paling kiri. Solusi diubah balik ke papan asli sesuai arah.
template <int N>
__attribute__((noinline)) void keluarkan2(Data2* d, u64 t) {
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
struct Mesin2 {
  static constexpr unsigned penuh = (1u << N) - 1;
  // Baris R sedang diisi dari kandidat `bebas`. kol/ka/ki: kolom dan diagonal (relatif, digeser 1 bit per baris).
  template <int R>
  static void cari(Data2* d, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr int r1 = R + 1;
    if constexpr (r1 == N - 2) {
      // Dua baris terakhir dan dua kolom kosong x < y: cukup cek dua kemungkinan (x lalu y, atau y lalu x).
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
          if (ok1) keluarkan2<N>(d, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) keluarkan2<N>(d, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int jarak = N - 1 - r1;              // jarak baris r1 ke baris terakhir
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = d->boleh[r1] & ~(kol2 | ka2 | ki2);     // kandidat baris berikutnya
        if (calon == 0) continue;
        // Cek dini: baris terakhir harus masih punya sel yang tidak diserang.
        if ((d->boleh[N - 1] & ~(kol2 | (ka2 << jarak) | (ki2 >> jarak))) == 0) continue;
        cari<r1>(d, calon, kol2, ka2, ki2, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    }
  }
};

void jalankan2(Data2* d, int n) {                  // n = 4..16, boleh[0] tidak kosong
  switch (n) {
    case 4: Mesin2<4>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 5: Mesin2<5>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 6: Mesin2<6>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 7: Mesin2<7>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 8: Mesin2<8>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 9: Mesin2<9>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 10: Mesin2<10>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 11: Mesin2<11>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 12: Mesin2<12>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 13: Mesin2<13>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 14: Mesin2<14>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 15: Mesin2<15>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 16: Mesin2<16>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    default: break;
  }
}

// ============================================== Pintu masuk dan aturan pilih ==============================================
std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  Hasil hasil;
  if (n < 1 || n > 16) return hasil;               // di luar ukuran yang didukung
  const unsigned penuh = (1u << n) - 1;
  unsigned sisa = penuh, kol = 0, d1 = 0, d2 = 0;  // sisa: bit r = 1 jika baris r belum punya ratu
  u64 jalur = 0;
  for (const auto& q : preplaced) {
    int r = q.first, c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return hasil;   // ratu di luar papan: tidak ada solusi
    if (((sisa >> r) & 1u) == 0) {                 // baris ini sudah punya ratu terkunci
      if ((int)((jalur >> (4 * r)) & 15u) == c) continue;   // ratu yang sama ditulis dua kali: abaikan
      return hasil;                                // dua ratu di satu baris: tidak ada solusi
    }
    unsigned bit = 1u << c, e1 = 1u << (r + c), e2 = 1u << (c - r + n - 1);
    if (((kol & bit) | (d1 & e1) | (d2 & e2)) != 0) return hasil;   // saling serang dengan ratu terkunci lain
    kol |= bit;
    d1 |= e1;
    d2 |= e2;
    sisa &= ~(1u << r);
    jalur |= (u64)c << (4 * r);
  }
  if (sisa == 0) {                                 // semua baris terkunci (dan sah): tepat satu solusi
    hasil.reserve(1);
    keluarkan1(&hasil, n, jalur);
    return hasil;
  }
  // Batas atas banyak solusi = hasil kali banyak kandidat setiap baris kosong (dibatasi 2^16). Sekaligus: baris kosong
  // tanpa kandidat berarti tidak ada solusi. Tempat yang dipesan tetapi tidak dipakai tidak pernah ditulis.
  unsigned batas = 1;
  for (unsigned s = sisa; s != 0; s &= s - 1) {
    int j = __builtin_ctz(s);
    unsigned x = ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))) & penuh;
    if (x == 0) return hasil;
    if (batas < 65536u) batas *= (unsigned)__builtin_popcount(x);
  }
  hasil.reserve(batas < 65536u ? batas : 65536u);
  if (batas < 4096u || n < 4) {                    // papan ringan: mesin 1
    cari1(&hasil, n, sisa, kol, d1, d2, jalur);
    return hasil;
  }
  // Papan berat: mesin 2. boleh[j] = kandidat baris kosong j, atau kolom ratu terkunci di baris j.
  Data2 d;
  d.hasil = &hasil;
  d.arah = 0;
  for (int j = 0; j < n; ++j)
    d.boleh[j] = ((sisa >> j) & 1u) ? ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))) & penuh : 1u << ((jalur >> (4 * j)) & 15u);
  // Pilih arah: sel terlarang di baris-baris awal memangkas pohon paling banyak. Skor = jumlah (sel terlarang di baris i
  // papan yang dicari) * (n - i); arah dengan skor terbesar dipakai (rencana v2: rata-rata 25-33 % simpul lebih sedikit).
  unsigned bolehKolom[16];                         // bolehKolom[c]: bit r = 1 jika (r, c) boleh (papan ditranspos)
  for (int c = 0; c < n; ++c) {
    unsigned m = 0;
    for (int r = 0; r < n; ++r) m |= ((d.boleh[r] >> c) & 1u) << r;
    bolehKolom[c] = m;
  }
  int skor[4] = {0, 0, 0, 0};
  for (int q = 0; q < n; ++q) {
    int tb = n - __builtin_popcount(d.boleh[q]), tk = n - __builtin_popcount(bolehKolom[q]);
    skor[0] += tb * (n - q);                       // asli: baris q dicari di urutan ke-q
    skor[1] += tb * (q + 1);                       // dibalik: baris q dicari di urutan ke-(n-1-q)
    skor[2] += tk * (n - q);                       // ditranspos: kolom q menjadi baris q
    skor[3] += tk * (q + 1);                       // ditranspos lalu dibalik: kolom q menjadi baris n-1-q
  }
  for (int a = 1; a < 4; ++a)
    if (skor[a] > skor[d.arah]) d.arah = a;
  if (d.arah == 1) {
    for (int i = 0; i < n / 2; ++i) {              // tukar baris i dan n-1-i
      unsigned t = d.boleh[i];
      d.boleh[i] = d.boleh[n - 1 - i];
      d.boleh[n - 1 - i] = t;
    }
  } else if (d.arah >= 2) {
    for (int i = 0; i < n; ++i) d.boleh[i] = bolehKolom[d.arah == 2 ? i : n - 1 - i];
  }
  if (d.boleh[0] == 0) return hasil;               // baris pertama yang dicari tanpa kandidat
  jalankan2(&d, n);
  return hasil;
}
