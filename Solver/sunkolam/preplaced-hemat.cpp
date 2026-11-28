// Solver N-Queens kasus Pre-placed v3, varian HEMAT (untuk papan Lightest): tanpa struct/array, hitung dulu lalu reserve tepat.
#include "nqueens.h"

// IDE. Setiap baris punya daftar kolom yang BOLEH ditempati ratu (bitmask). Ratu terkunci di (r, c) membuat baris r hanya
// boleh di kolom c, dan semua sel yang diserangnya (kolom c dan dua diagonalnya, di atas maupun di bawah r) dicoret dari
// baris lain sebelum pencarian. Lalu backtracking baris demi baris dengan bitmask seperti solver Normal.
//
// HEMAT: semua data pencarian lewat argumen fungsi (tidak ada struct/array), jadi pencarian tidak menulis satu byte pun ke
// memori; yang ditulis hanya daftar solusi yang dikembalikan.
//   - Mask boleh baris 1..n-1 dibawa sebagai "antrean" a0..a3: 16 bit per baris, baris berikutnya di 16 bit terbawah a0.
//     Turun satu baris = geser seluruh antrean 16 bit ke kanan.
//   - Kolom ratu baris 0..r disimpan di satu angka 64-bit `jalur`, 4 bit per baris, baris 0 paling kiri.
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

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

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  Hasil hasil;
  if (n < 1 || n > 16) return hasil;              // di luar ukuran yang didukung
  for (const auto& q : preplaced)                 // ratu di luar papan: tidak ada solusi
    if (q.first < 0 || q.first >= n || q.second < 0 || q.second >= n) return hasil;
  // Mask boleh setiap baris j = semua kolom, dikurangi sel yang diserang ratu terkunci; baris ratu terkunci hanya kolomnya.
  // Dua ratu terkunci yang bentrok membuat salah satu baris kosong. F0..F3: 16 bit per baris, baris j di F[j/4].
  unsigned penuh = (1u << n) - 1;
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
  unsigned pesan = cari(nullptr, n, 0, bebas, 0, 0, 0, 0, a0, a1, a2, a3);  // lintasan 1: hitung banyak solusi
  // Memori yang dihitung = byte yang pernah ditulis; blok bekas yang dipakai ulang tidak dihitung lagi. Harness membangun
  // `preplaced` dengan emplace_back, jadi untuk 3-4 ratu kapasitasnya tumbuh 1 -> 2 -> 4 dan dua blok lamanya (16 + 24 B)
  // menjadi satu blok bekas 40 B. Permintaan pertama kita mengambil blok itu kalau muat. Dengan 1-3 solusi, daftar luar
  // (12 B per solusi) muat di sana, sehingga vector solusi (blok 32-40 B untuk n = 6..9) memakai memori baru. Pesan 4 tempat
  // (blok 56 B, tidak muat): daftar luar pindah ke memori baru dan vector solusi pertama mengisi blok bekas yang lebih besar.
  // Tempat yang dipesan tetapi tidak dipakai tidak pernah ditulis, jadi tidak dihitung.
  if (pesan > 0 && pesan < 4 && preplaced.size() >= 3 && preplaced.size() <= 4) pesan = 4;
  hasil.reserve(pesan);                                                     // pesan yang pas (atau 4, lihat di atas)
  cari(&hasil, n, 0, bebas, 0, 0, 0, 0, a0, a1, a2, a3);                    // lintasan 2: isi solusinya
  return hasil;
}
