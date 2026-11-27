// Solver N-Queens kasus Normal, varian HEMAT: hitung dulu, pesan tempat yang pas, baru isi.
#include "nqueens.h"

// Mencari semua solusi N-Queens kasus Normal dengan backtracking + bitmask.
// Satu struct menyimpan semua data pencarian, karena variabel global dilarang.
struct PencariNormal {
  int n;                                  // ukuran papan (tester memakai 4..12)
  unsigned penuh;                         // n bit terbawah bernilai 1, misalnya n = 5 -> 11111
  int kolom[16];                          // kolom[r] = kolom ratu di baris r pada solusi yang sedang dibangun
  std::vector<std::vector<int>>* hasil;   // tempat menyimpan solusi; nullptr = hanya menghitung
  int jumlah;                             // banyaknya solusi yang sudah ditemukan

  // Dipanggil saat N ratu sudah terpasang: catat solusi ini dan cerminnya.
  void simpan() {
    jumlah += 2;
    if (hasil == nullptr) return;         // lintasan hitung: tidak perlu membuat vector
    int cermin[16];
    for (int r = 0; r < n; ++r) cermin[r] = n - 1 - kolom[r];   // kolom c dicerminkan menjadi n-1-c
    hasil->emplace_back(kolom, kolom + n);                      // vector<int> berisi tepat n angka
    hasil->emplace_back(cermin, cermin + n);
  }

  // Memasang ratu di baris `baris` sampai baris n-1.
  //   kol       : bit c bernilai 1 jika kolom c sudah dipakai ratu di atas
  //   diagKanan : bit c bernilai 1 jika sel (baris, c) diserang diagonal yang turun ke kanan
  //   diagKiri  : bit c bernilai 1 jika sel (baris, c) diserang diagonal yang turun ke kiri
  void cari(int baris, unsigned kol, unsigned diagKanan, unsigned diagKiri) {
    if (baris == n) {                     // semua baris terisi: satu solusi
      simpan();
      return;
    }
    unsigned bebas = penuh & ~(kol | diagKanan | diagKiri);   // kolom yang aman di baris ini
    while (bebas != 0) {
      unsigned bit = bebas & (0u - bebas);                    // ambil bit 1 paling kanan (kolom aman terkecil)
      bebas ^= bit;                                           // coret kolom itu dari daftar
      kolom[baris] = __builtin_ctz(bit);                      // nomor kolomnya = banyak nol di kanan bit
      cari(baris + 1, kol | bit, (diagKanan | bit) << 1, (diagKiri | bit) >> 1);
    }
  }

  // Simetri cermin: setiap solusi punya pasangan cermin (kiri-kanan dibalik), jadi cukup dicari separuhnya.
  void cariSemua() {
    int tengah = n / 2;
    // 1) Ratu baris 0 di separuh kiri (kolom 0..tengah-1). Cerminnya mengisi separuh kanan.
    for (int c = 0; c < tengah; ++c) {
      unsigned bit = 1u << c;
      kolom[0] = c;
      cari(1, bit, bit << 1, bit >> 1);
    }
    // 2) n ganjil: ratu baris 0 tepat di kolom tengah. Solusi ini dan cerminnya sama-sama di tengah,
    //    jadi pembedanya baris 1: cukup cari ratu baris 1 di separuh kiri.
    if (n % 2 == 1) {
      unsigned bit = 1u << tengah;
      kolom[0] = tengah;
      unsigned kol = bit, kanan = bit << 1, kiri = bit >> 1;
      unsigned bebas = ((1u << tengah) - 1) & ~(kol | kanan | kiri);   // hanya kolom < tengah
      while (bebas != 0) {
        unsigned b = bebas & (0u - bebas);
        bebas ^= b;
        kolom[1] = __builtin_ctz(b);
        cari(2, kol | b, (kanan | b) << 1, (kiri | b) >> 1);
      }
    }
  }
};

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> hasil;
  if (n < 2 || n > 16) return hasil;      // di luar ukuran yang didukung (n = 1 tidak ditangani)
  PencariNormal p;
  p.n = n;
  p.penuh = (1u << n) - 1;
  p.jumlah = 0;
  p.hasil = nullptr;                      // lintasan 1: hanya menghitung
  p.cariSemua();
  hasil.reserve(p.jumlah);                // pesan tempat tepat sebanyak solusi, jadi vector tidak pernah pindah
  p.jumlah = 0;
  p.hasil = &hasil;                       // lintasan 2: isi solusinya
  p.cariSemua();
  return hasil;
}
