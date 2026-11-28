// Solver N-Queens kasus Pre-placed v3, varian CEPAT-B (cadangan Fastest): jalur ringan = mesin hemat, papan berat = mesin 2.
#include "nqueens.h"

// IDE. Sama dengan preplaced-hemat.cpp untuk papan ringan (batas atas solusi < 4096): mask boleh per baris dibawa di
// argumen, hitung dulu lalu pesan tempat yang pas (jalur ini yang terukur paling cepat di server untuk papan ringan, #798).
// Papan berat memakai mesin 2 dari preplaced-cepat.cpp (template pada N + cek dini baris terakhir + pilih 4 arah).
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// ============================================ Mesin 1: mesin hemat (argumen) ============================================
// Menambahkan satu solusi (jalur t) ke hasil sebagai vector<int> berisi tepat n angka.
// emplace_back() tanpa argumen lalu resize(n): emplace_back(n) menerima n lewat referensi sehingga n ditulis ke stack.
// noinline + dua pemanggil (cari dan papan 1x1): isi emplace_back tidak disalin ke dalam cari().
__attribute__((noinline)) void keluarkan(Hasil* hasil, int n, u64 t) {
  hasil->emplace_back();
  std::vector<int>& v = hasil->back();
  v.resize(n);
  for (int r = n - 1; r >= 0; --r) {              // 4 bit paling kanan = baris terakhir
    v[r] = (int)(t & 15u);
    t >>= 4;
  }
}

// Baris r punya kandidat `bebas` (pemanggil menjamin tidak kosong). kol/ka/ki: kolom dan dua diagonal yang diserang.
// Hasilnya = banyak solusi di bawah simpul ini. hasil == nullptr: hanya menghitung.
unsigned cari(Hasil* hasil, int n, int r, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur,
              u64 a0, u64 a1, u64 a2, u64 a3) {
  unsigned boleh1 = (unsigned)a0 & 0xFFFFu;       // kolom yang boleh di baris r+1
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
      jumlah += cari(hasil, n, r1, calon, kol2, ka2, ki2, j2, b0, b1, b2, b3);
    }
  } while (bebas != 0);
  return jumlah;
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
  if (n < 1 || n > 16) return hasil;              // di luar ukuran yang didukung
  for (const auto& q : preplaced)                 // ratu di luar papan: tidak ada solusi
    if (q.first < 0 || q.first >= n || q.second < 0 || q.second >= n) return hasil;
  // Mask boleh setiap baris j = semua kolom, dikurangi sel yang diserang ratu terkunci; baris ratu terkunci hanya kolomnya.
  // Dua ratu terkunci yang bentrok membuat salah satu baris kosong. F0..F3: 16 bit per baris, baris j di F[j/4].
  unsigned penuh = (1u << n) - 1, batas = 1;          // batas: hasil kali banyak kandidat setiap baris (maks 2^16)
  u64 F0 = 0, F1 = 0, F2 = 0, F3 = 0;
  for (int j = 0; j < n; ++j) {
    unsigned m = penuh;
    for (const auto& q : preplaced) {
      unsigned bit = 1u << q.second;
      if (q.first == j) {                         // baris ratu terkunci: hanya kolomnya
        m &= bit;
      } else {                                    // baris lain: coret kolom c dan dua sel diagonal
        int jarak = j > q.first ? j - q.first : q.first - j;
        m &= ~(bit | (bit << jarak) | (bit >> jarak));
      }
    }
    if (m == 0) return hasil;                     // baris tanpa kandidat: tidak ada solusi
    if (batas < 65536u) batas *= (unsigned)__builtin_popcount(m);
    u64 g = (u64)m << (16 * (j & 3));
    if (j < 4) F0 |= g; else if (j < 8) F1 |= g; else if (j < 12) F2 |= g; else F3 |= g;
  }
  if (n == 1) {                                   // papan 1x1: tidak ada baris berikutnya
    hasil.reserve(1);
    keluarkan(&hasil, 1, 0);
    return hasil;
  }
  unsigned bebas = (unsigned)F0 & 0xFFFFu;        // kandidat baris 0; antrean = baris 1..n-1
  u64 a0 = (F0 >> 16) | (F1 << 48), a1 = (F1 >> 16) | (F2 << 48), a2 = (F2 >> 16) | (F3 << 48), a3 = F3 >> 16;
  if (batas < 4096u || n < 4) {                    // papan ringan: mesin 1 (hitung, pesan tepat, isi)
    hasil.reserve(cari(nullptr, n, 0, bebas, 0, 0, 0, 0, a0, a1, a2, a3));
    cari(&hasil, n, 0, bebas, 0, 0, 0, 0, a0, a1, a2, a3);
    return hasil;
  }
  // Papan berat: mesin 2. boleh[j] = mask baris j (16 bit ke-(j % 4) dari F[j / 4]).
  hasil.reserve(batas < 65536u ? batas : 65536u);
  Data2 d;
  d.hasil = &hasil;
  d.arah = 0;
  for (int j = 0; j < n; ++j) {
    u64 w = j < 4 ? F0 : (j < 8 ? F1 : (j < 12 ? F2 : F3));
    d.boleh[j] = (unsigned)(w >> (16 * (j & 3))) & 0xFFFFu;
  }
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
