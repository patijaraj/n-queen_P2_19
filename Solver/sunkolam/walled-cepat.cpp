// Solver N-Queens kasus Walled, varian CEPAT (untuk peringkat Fastest). Tim Sun Kolam.
//
// Dua algoritma, dipilih dari kepadatan dinding:
//   - dinding < 30% sel  : branch and bound per segmen (struct PencariWalled, sama persis dengan walled-hemat.cpp);
//   - dinding >= 30% sel : pemrograman dinamis (DP) baris demi baris dengan memo (struct PencariDP).
// Keduanya mengembalikan semua papan dengan jumlah ratu maksimum, masing-masing tepat sekali.
#include "nqueens.h"

// Jenis garis: 0 = baris, 1 = kolom, 2 = diagonal "\" (turun ke kanan), 3 = diagonal "/" (turun ke kiri).
// Satu garis disimpan sebagai masker 12 bit. Baris r: bit c. Kolom c, diagonal "\" (c-r+n-1), diagonal "/" (r+c): bit r.
// Sel ditulis sebagai satu angka id = r*12 + c.
struct PencariWalled {
  int n;
  int banyakGaris[4];             // baris dan kolom: n, diagonal: 2n-1
  unsigned short bebas[4][23];    // sel bukan dinding (tetap)
  unsigned short hidup[4][23];    // sel yang masih boleh diberi ratu
  unsigned short adaRatu[4][23];  // sel yang berisi ratu
  int segHidup[4];                // banyak segmen yang masih punya sel hidup, per jenis
  unsigned char status[144];      // 0 hidup, 1 berisi ratu atau diserang, 2 dikecualikan (harus diserang nanti)
  unsigned char tumpukan[144];    // sel yang dimatikan, untuk dikembalikan saat mundur
  int puncak;                     // banyak isi tumpukan
  bool gagal;                     // ada sel dikecualikan yang tidak mungkin diserang lagi
  int terbaik;                    // fase 1: ratu terbanyak sejauh ini; sesudah fase 1: M (maksimum)
  int jumlahPapan;                // banyak papan dengan M ratu yang sudah dicatat
  unsigned char ratu[144];        // id sel ratu pada papan yang sedang dibangun
  std::vector<std::vector<std::pair<int, int>>>* hasil;  // nullptr = hanya menghitung

  int garis(int t, int r, int c) const {
    if (t == 0) return r;
    if (t == 1) return c;
    if (t == 2) return c - r + n - 1;
    return r + c;
  }
  static int posisi(int t, int r, int c) { return t == 0 ? c : r; }
  int selDari(int t, int g, int b) const {  // id sel untuk bit b pada garis g jenis t
    if (t == 0) return g * 12 + b;
    if (t == 1) return b * 12 + g;
    if (t == 2) return b * 12 + (g + b - (n - 1));
    return b * 12 + (g - b);
  }
  // Segmen di masker F yang memuat bit b: rangkaian bit 1 berurutan di sekitar b.
  static unsigned segmenDari(unsigned F, int b) {
    unsigned nolDiBawah = ~F & ((1u << b) - 1);                       // dinding (bit 0) di bawah b
    int awal = nolDiBawah ? 32 - __builtin_clz(nolDiBawah) : 0;       // bit pertama segmen
    unsigned atas = F & ~((1u << awal) - 1);
    return atas & ~(atas + (1u << awal));                             // penjumlahan menghapus rangkaian itu
  }

  // Sel y yang dikecualikan masih bisa diserang jika salah satu dari 4 segmennya berisi ratu atau masih punya sel hidup.
  bool masihBisaDiserang(int id) const {
    int r = id / 12, c = id % 12;
    for (int t = 0; t < 4; ++t) {
      int g = garis(t, r, c);
      unsigned s = segmenDari(bebas[t][g], posisi(t, r, c));
      if ((adaRatu[t][g] | hidup[t][g]) & s) return true;
    }
    return false;
  }
  // Segmen s baru saja kehilangan sel hidup terakhirnya dan tidak berisi ratu: periksa sel dikecualikan di dalamnya.
  void periksaSegmenMati(int t, int g, unsigned s) {
    while (s) {
      int id = selDari(t, g, __builtin_ctz(s));
      s &= s - 1;
      if (status[id] == 2 && !masihBisaDiserang(id)) {
        gagal = true;
        return;
      }
    }
  }
  void matikan(int id, unsigned char alasan) {
    int r = id / 12, c = id % 12;
    status[id] = alasan;
    tumpukan[puncak++] = (unsigned char)id;
    for (int t = 0; t < 4; ++t) {
      int g = garis(t, r, c), b = posisi(t, r, c);
      hidup[t][g] &= (unsigned short)~(1u << b);
      unsigned s = segmenDari(bebas[t][g], b);
      if ((hidup[t][g] & s) == 0) {  // segmen ini baru mati
        --segHidup[t];
        if ((adaRatu[t][g] & s) == 0) periksaSegmenMati(t, g, s);
      }
    }
  }
  void kembalikan(int sampai) {  // batalkan semua matikan() sejak tumpukan berisi `sampai`
    while (puncak > sampai) {
      int id = tumpukan[--puncak];
      int r = id / 12, c = id % 12;
      status[id] = 0;
      for (int t = 0; t < 4; ++t) {
        int g = garis(t, r, c), b = posisi(t, r, c);
        if ((hidup[t][g] & segmenDari(bebas[t][g], b)) == 0) ++segHidup[t];  // segmen hidup lagi
        hidup[t][g] |= (unsigned short)(1u << b);
      }
    }
  }
  void matikanSegmen(int t, int g, unsigned s, unsigned char alasan) {
    unsigned m = hidup[t][g] & s;
    while (m) {
      int id = selDari(t, g, __builtin_ctz(m));
      m &= m - 1;
      matikan(id, alasan);
    }
  }
  void pasang(int id) {  // ratu di id: semua sel hidup di 4 segmennya (termasuk id) mati
    int r = id / 12, c = id % 12;
    for (int t = 0; t < 4; ++t) adaRatu[t][garis(t, r, c)] |= (unsigned short)(1u << posisi(t, r, c));
    for (int t = 0; t < 4; ++t) {
      int g = garis(t, r, c);
      matikanSegmen(t, g, segmenDari(bebas[t][g], posisi(t, r, c)), 1);
    }
  }
  void lepas(int id) {
    int r = id / 12, c = id % 12;
    for (int t = 0; t < 4; ++t) adaRatu[t][garis(t, r, c)] &= (unsigned short)~(1u << posisi(t, r, c));
  }
  void catat(int k) {
    ++jumlahPapan;
    if (hasil == nullptr) return;
    hasil->emplace_back(k);  // papan berisi k pasangan (baris, kolom)
    std::vector<std::pair<int, int>>& papan = hasil->back();
    for (int i = 0; i < k; ++i) papan[i] = std::pair<int, int>(ratu[i] / 12, ratu[i] % 12);
  }

  // FASE 1: cari M (pangkas jika batas <= terbaik). FASE 2: kumpulkan papan dengan k == M (pangkas jika batas < M).
  template <int FASE>
  void cari(int k) {
    int t0 = 0;  // jenis dengan segmen hidup paling sedikit
    for (int t = 1; t < 4; ++t)
      if (segHidup[t] < segHidup[t0]) t0 = t;
    if (segHidup[t0] == 0) {  // tidak ada sel hidup lagi: papan selesai (dan maksimal)
      if (FASE == 1) {
        if (k > terbaik) terbaik = k;
      } else if (k == terbaik) {
        catat(k);
      }
      return;
    }
    int batas = k + segHidup[t0];
    if (FASE == 1 ? batas <= terbaik : batas < terbaik) return;
    // MRV: segmen jenis t0 dengan sel hidup paling sedikit
    int gPilih = 0, kecil = 99;
    unsigned sPilih = 0;
    for (int g = 0; g < banyakGaris[t0] && kecil > 1; ++g) {
      unsigned h = hidup[t0][g];
      while (h) {
        unsigned s = segmenDari(bebas[t0][g], __builtin_ctz(h));
        int jumlah = __builtin_popcount(h & s);
        if (jumlah < kecil) {
          kecil = jumlah;
          gPilih = g;
          sPilih = s;
          if (jumlah == 1) break;
        }
        h &= ~s;
      }
    }
    int simpanPuncak = puncak;
    // Cabang 1..: ratu di salah satu sel hidup segmen terpilih
    unsigned m = hidup[t0][gPilih] & sPilih;
    while (m) {
      int id = selDari(t0, gPilih, __builtin_ctz(m));
      m &= m - 1;
      ratu[k] = (unsigned char)id;
      pasang(id);
      if (!gagal) cari<FASE>(k + 1);
      gagal = false;
      kembalikan(simpanPuncak);
      lepas(id);
    }
    // Cabang terakhir: segmen terpilih dibiarkan kosong. Segmen jenis t0 berkurang tepat satu,
    // jadi batas anak = batas - 1 (atau kurang). Lewati jika itu pasti dipangkas.
    if (FASE == 1 ? batas - 1 > terbaik : batas - 1 >= terbaik) {
      matikanSegmen(t0, gPilih, sPilih, 2);
      if (!gagal) cari<FASE>(k);
      gagal = false;
      kembalikan(simpanPuncak);
    }
  }
};

// DP baris demi baris. Keadaan di awal baris r = (r, kol, d1, d2): sel baris r yang diserang dari atas lewat kolom,
// diagonal "\" dan diagonal "/" (sinar serangan berhenti di dinding). Masa depan hanya bergantung pada keadaan ini, jadi
// h(keadaan) = ratu terbanyak di baris r..n-1 cukup dihitung sekali lalu disimpan (memo). Fase A menghitung M = h(awal).
// Fase B membangun papan dan hanya masuk ke baris berikutnya jika ratu sejauh ini + h(keadaan berikutnya) == M,
// sehingga tidak ada cabang yang sia-sia.
struct PencariDP {
  int n;
  unsigned bebas[13];                     // sel bukan dinding per baris; bebas[n] = 0
  unsigned segmenBaris[12][7];            // masker tiap segmen baris r, diakhiri 0 (paling banyak 6 segmen)
  std::vector<unsigned long long> tabel;  // memo h: open addressing, entri 0 = kosong
  int geser;                              // 64 - log2(ukuran tabel)
  int isi;                                // banyak entri terisi
  int M;
  unsigned char ratu[144];                // id sel (r*12+c) ratu pada papan yang sedang dibangun
  std::vector<std::vector<std::pair<int, int>>>* hasil;

  // Kunci 40 bit: r (4 bit) | d2 | d1 | kol (masing-masing 12 bit). Entri tabel = (kunci | penanda) << 8 | h.
  static unsigned long long kunci(int r, unsigned kol, unsigned d1, unsigned d2) {
    return ((unsigned long long)r << 36) | ((unsigned long long)d2 << 24) | ((unsigned long long)d1 << 12) | kol;
  }
  size_t awalCari(unsigned long long k) const { return (size_t)((k * 0x9E3779B97F4A7C15ull) >> geser); }
  int ambil(unsigned long long k) const {  // nilai h untuk kunci k, atau -1 jika belum ada
    unsigned long long dicari = k | (1ull << 40);
    size_t topeng = tabel.size() - 1;
    for (size_t i = awalCari(k);; i = (i + 1) & topeng) {
      unsigned long long e = tabel[i];
      if (e == 0) return -1;
      if ((e >> 8) == dicari) return (int)(e & 255);
    }
  }
  void letakkan(unsigned long long e) {  // e sudah berpenanda; cari slot kosong (linear probing)
    size_t topeng = tabel.size() - 1;
    size_t i = awalCari((e >> 8) & ((1ull << 40) - 1));
    while (tabel[i]) i = (i + 1) & topeng;
    tabel[i] = e;
    ++isi;
  }
  void masukkan(unsigned long long k, int nilai) {
    if (2 * (isi + 1) > (int)tabel.size()) {  // muatan akan > 1/2: gandakan tabel, masukkan ulang isinya
      std::vector<unsigned long long> lama;
      lama.swap(tabel);
      tabel.assign(lama.size() * 2, 0);
      --geser;
      isi = 0;
      for (size_t i = 0; i < lama.size(); ++i)
        if (lama[i]) letakkan(lama[i]);
    }
    letakkan(((k | (1ull << 40)) << 8) | (unsigned long long)nilai);
  }

  // h: ratu terbanyak yang masih bisa dipasang di baris r..n-1.
  int h(int r, unsigned kol, unsigned d1, unsigned d2) {
    if (r == n) return 0;
    unsigned long long k = kunci(r, kol, d1, d2);
    int v = ambil(k);
    if (v >= 0) return v;
    v = pilihBaris(r, 0, 0, kol, d1, d2);
    masukkan(k, v);
    return v;
  }
  // Coba semua isi baris r, segmen demi segmen (tiap segmen: kosong, atau satu sel yang tidak diserang).
  int pilihBaris(int r, int j, unsigned q, unsigned kol, unsigned d1, unsigned d2) {
    unsigned seg = segmenBaris[r][j];
    if (seg == 0) {  // baris r selesai dengan ratu q: geser serangan ke baris r+1, potong di dinding
      unsigned bb = bebas[r + 1];
      return __builtin_popcount(q) + h(r + 1, (kol | q) & bb, ((d1 | q) << 1) & bb, ((d2 | q) >> 1) & bb);
    }
    int terbaik = pilihBaris(r, j + 1, q, kol, d1, d2);  // segmen ini kosong
    unsigned bisa = seg & ~(kol | d1 | d2);
    while (bisa) {
      unsigned bit = bisa & (0u - bisa);
      bisa ^= bit;
      int v = pilihBaris(r, j + 1, q | bit, kol, d1, d2);
      if (v > terbaik) terbaik = v;
    }
    return terbaik;
  }
  // Fase B: bangun semua papan dengan M ratu. k = banyak ratu sejauh ini.
  void telusuri(int r, int j, unsigned q, unsigned kol, unsigned d1, unsigned d2, int k) {
    if (r == n) {
      hasil->emplace_back(k);
      std::vector<std::pair<int, int>>& papan = hasil->back();
      for (int i = 0; i < k; ++i) papan[i] = std::pair<int, int>(ratu[i] / 12, ratu[i] % 12);
      return;
    }
    unsigned seg = segmenBaris[r][j];
    if (seg == 0) {
      unsigned bb = bebas[r + 1];
      unsigned nk = (kol | q) & bb, n1 = ((d1 | q) << 1) & bb, n2 = ((d2 | q) >> 1) & bb;
      if (k + h(r + 1, nk, n1, n2) == M) telusuri(r + 1, 0, 0, nk, n1, n2, k);
      return;
    }
    unsigned bisa = seg & ~(kol | d1 | d2);
    while (bisa) {
      unsigned bit = bisa & (0u - bisa);
      bisa ^= bit;
      ratu[k] = (unsigned char)(r * 12 + __builtin_ctz(bit));
      telusuri(r, j + 1, q | bit, kol, d1, d2, k + 1);
    }
    telusuri(r, j + 1, q, kol, d1, d2, k);
  }
};

std::vector<std::vector<std::pair<int, int>>> selesaikanBB(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<std::pair<int, int>>> hasil;
  PencariWalled p;
  p.n = n;
  p.banyakGaris[0] = p.banyakGaris[1] = n;
  p.banyakGaris[2] = p.banyakGaris[3] = 2 * n - 1;
  for (int t = 0; t < 4; ++t)
    for (int g = 0; g < p.banyakGaris[t]; ++g) p.bebas[t][g] = p.adaRatu[t][g] = 0;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      if (grid[r][c] != 'W') {
        for (int t = 0; t < 4; ++t) p.bebas[t][p.garis(t, r, c)] |= (unsigned short)(1u << p.posisi(t, r, c));
        p.status[r * 12 + c] = 0;
      }
  for (int t = 0; t < 4; ++t) {
    p.segHidup[t] = 0;
    for (int g = 0; g < p.banyakGaris[t]; ++g) {
      unsigned f = p.bebas[t][g];
      p.hidup[t][g] = (unsigned short)f;
      p.segHidup[t] += __builtin_popcount(f & ~(f << 1));  // banyak bit awal segmen
    }
  }
  p.puncak = 0;
  p.gagal = false;
  p.hasil = nullptr;
  p.terbaik = 0;
  p.cari<1>(0);  // fase 1: M = p.terbaik
  p.hasil = &hasil;
  p.jumlahPapan = 0;
  p.cari<2>(0);  // fase 2: langsung simpan papan (tanpa menghitung dulu, demi waktu)
  return hasil;
}

std::vector<std::vector<std::pair<int, int>>> selesaikanDP(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<std::pair<int, int>>> hasil;
  PencariDP p;
  p.n = n;
  for (int r = 0; r < n; ++r) {
    unsigned b = 0;
    for (int c = 0; c < n; ++c)
      if (grid[r][c] != 'W') b |= 1u << c;
    p.bebas[r] = b;
    int j = 0;
    while (b) {  // pecah baris menjadi segmen: rangkaian bit 1, mulai dari yang terendah
      unsigned rendah = b & (0u - b);
      unsigned seg = b & ~(b + rendah);
      p.segmenBaris[r][j++] = seg;
      b ^= seg;
    }
    p.segmenBaris[r][j] = 0;
  }
  p.bebas[n] = 0;
  p.tabel.assign(256, 0);
  p.geser = 64 - 8;  // 256 = 2^8
  p.isi = 0;
  p.M = p.h(0, 0, 0, 0);  // fase A
  p.hasil = &hasil;
  p.telusuri(0, 0, 0, 0, 0, 0, 0);  // fase B
  return hasil;
}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  if (n < 1 || n > 12) return {};  // di luar ukuran yang didukung struct
  int dinding = 0;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      if (grid[r][c] == 'W') ++dinding;
  if (10 * dinding >= 3 * n * n) return selesaikanDP(n, grid);  // dinding >= 30%: DP
  return selesaikanBB(n, grid);
}
