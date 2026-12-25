module

public import ChaosF.Section3.Proofs.SparseDhigh5
public import ChaosF.Section3.Proofs.SparseSum6
public import ChaosF.Section3.Proofs.SparseCells2
public import ChaosF.Section3.Proofs.SparseNum2

/-! # Part F, Section 3: the high part, sixth part (part (c), second family: `L⁵ V > R₁`)

For one size `V` with `L⁵ V > R₁` (so `V ≥ R_flat` for `N` large), the integral over `[0, t_f]` of the
second-family cell sums over the slabs `[n H_V, (n+1) H_V]` and the centres `q` is bounded by
`C L^{m'} N^{-ν} (k + calZ(L¹² R))`. The proof is that of `sh_V1`: `st_line2` bounds each cell,
`ss_glob2` sums the budgets over the slabs and centres, and `sn_4`, `sn_5` bound the constants. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `log(2N)^p ≤ K N^c` (a local copy of `mg_log_pow`). -/
lemma sh6_log_pow (p : ℕ) (c : ℝ) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → logScale N ^ p ≤ K * (N : ℝ) ^ c := by
  set ε : ℝ := c / (2 * (p + 1)) with hεdef
  have hε : 0 < ε := by positivity
  refine ⟨(2 : ℝ) ^ (c / 2) / ε ^ p, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h2N : (1 : ℝ) ≤ 2 * N := by linarith
  have hL0 : 0 ≤ logScale N := by unfold logScale RepulsiveChaos.logScale; exact Real.log_nonneg h2N
  have hL : logScale N ≤ (2 * (N : ℝ)) ^ ε / ε := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_rpow_div (by linarith) hε
  have hpos : (0 : ℝ) < 2 * N := by linarith
  calc logScale N ^ p ≤ ((2 * (N : ℝ)) ^ ε / ε) ^ p := pow_le_pow_left₀ hL0 hL p
    _ = (2 * (N : ℝ)) ^ (ε * p) / ε ^ p := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    _ ≤ (2 * (N : ℝ)) ^ (c / 2) / ε ^ p := by
        refine div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2N ?_) (by positivity)
        rw [hεdef]
        have : ε * p ≤ c / 2 := by
          rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact this
    _ = (2 : ℝ) ^ (c / 2) / ε ^ p * (N : ℝ) ^ (c / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ (2 : ℝ) ^ (c / 2) / ε ^ p * (N : ℝ) ^ c := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- `L⁵ N^{-ν/4} ≤ 1` for `N` large: the flat scale `R_flat = N^{-ν/4} R₁` is below `R₁ / L⁵`. -/
lemma sh6_flat_small (ν : ℝ) (hν : 0 < ν) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    logScale N ^ 5 * (N : ℝ) ^ (-ν / 4) ≤ 1 := by
  obtain ⟨K, hK, hLK⟩ := sh6_log_pow 5 (ν / 8) (by positivity)
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (ν / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  refine ⟨max N₀ 2, fun N hN hN2 => ?_⟩
  have hNK : K ≤ (N : ℝ) ^ (ν / 8) := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNp : 0 < (N : ℝ) ^ (ν / 8) := Real.rpow_pos_of_pos hN0 _
  have h1 := hLK N hN2
  calc logScale N ^ 5 * (N : ℝ) ^ (-ν / 4) ≤ (K * (N : ℝ) ^ (ν / 8)) * (N : ℝ) ^ (-ν / 4) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le _)
    _ = K * (N : ℝ) ^ (-ν / 8) := by
        rw [mul_assoc, ← Real.rpow_add hN0, show ν / 8 + -ν / 4 = -ν / 8 by ring]
    _ = K / (N : ℝ) ^ (ν / 8) := by
        rw [show -ν / 8 = -(ν / 8) by ring, Real.rpow_neg hN0.le]
        ring
    _ ≤ 1 := by rw [div_le_one hNp]; exact hNK

/-- **`sh_V2`**: the second-family cell sums of one size `V` with `L⁵ V > R₁` (and `V ≤ 2 R₀`). -/
theorem sh_V2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') (M₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Rflat N ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
      ∀ V : ℝ, P.IsSize N V → P.R1 N / logScale N ^ 5 < V → V ≤ 2 * P.R0 N →
        ∫ t in (0 : ℝ)..tf, ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
          (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
            2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) ≤
        C * logScale N ^ m' * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  obtain ⟨c₀, C₃, hc₀, hC₃, m₃, N₃, h3⟩ := st_line2 ζ hζ ν c C₀ C₁ m hν hc hC₀ hLA
  obtain ⟨Cg, hCg, Ng, hg⟩ := ss_glob2 ζ hζ C₀ C₁ c c₀ m M₀ hc hc₀ hC₀ hC₁
  obtain ⟨Nf, hf⟩ := sh6_flat_small ν hν
  refine ⟨2 * C₃ * Cg * (C₁ ^ 4 + 8 * C₁ ^ 2 + 1),
    mul_pos (mul_pos (mul_pos two_pos hC₃) hCg) (by positivity), m₃ + m + 17, max (max N₃ Ng) Nf,
    fun N hN hN4 P hP hA tf htf A entry γ f hG R hRf hL V hV hLV hV2 => ?_⟩
  have hNN3 : N₃ ≤ N := (le_max_left N₃ Ng).trans ((le_max_left _ Nf).trans hN)
  have hNNg : Ng ≤ N := (le_max_right N₃ Ng).trans ((le_max_left _ Nf).trans hN)
  have hNNf : Nf ≤ N := (le_max_right _ Nf).trans hN
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hk0 : 0 ≤ P.k := by linarith
  have hkpos : 0 < P.k := by linarith
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hν0 : 0 ≤ P.ν := by rw [hP]; exact hν.le
  have hcnu : (N : ℝ) ^ (-P.ν) = (N : ℝ) ^ (-ν) := by rw [hP]
  have hR1pos : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLn0 : 0 ≤ (N : ℝ) ^ (-ν) := Real.rpow_nonneg hN0.le _
  have h0 : 0 ≤ tf := htf.1
  have hVpos : 0 < V := by
    obtain ⟨l, hl', -⟩ := hV
    rw [hl']
    exact mul_pos (by positivity) hWr
  have hHV : 0 < P.HV N V := by
    unfold Params.HV
    exact mul_pos hH (lt_min one_pos (div_pos hR1pos hVpos))
  have hsys := hG.system
  -- the flat scale is below `V`: `R_flat ≤ R₁ / L⁵ < V`
  have hflat : logScale N ^ 5 * (N : ℝ) ^ (-ν / 4) ≤ 1 := hf N hNNf hN2
  have hRfV : P.Rflat N ≤ V := by
    have h1 : logScale N ^ 5 * P.Rflat N ≤ P.R1 N := by
      unfold Params.Rflat
      rw [hP]
      calc logScale N ^ 5 * ((N : ℝ) ^ (-ν / 4) * P.R1 N)
          = (logScale N ^ 5 * (N : ℝ) ^ (-ν / 4)) * P.R1 N := by ring
        _ ≤ 1 * P.R1 N := mul_le_mul_of_nonneg_right hflat hR1pos.le
        _ = P.R1 N := one_mul _
    have h2 : P.Rflat N ≤ P.R1 N / logScale N ^ 5 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_comm (P.Rflat N) (logScale N ^ 5)]
    exact h2.trans hLV.le
  have hcal0 := calZ_nonneg ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) hWr hH hR1pos hε h0
  have hsplit_n : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), (n : ℝ) * P.HV N V ≤ tf := by
    intro n hn
    have hn' : n ≤ ⌊tf / P.HV N V⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have h1 : (n : ℝ) ≤ tf / P.HV N V :=
      (Nat.cast_le.2 hn').trans (Nat.floor_le (div_nonneg h0 hHV.le))
    rwa [le_div_iff₀ hHV] at h1
  have cellint : ∀ (n : ℕ) (q : Phase), IntervalIntegrable (fun t =>
      if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
        2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) volume 0 tf :=
    fun n q => sh_ite_ii2 h0 ((shPhi_int ζ hζ.smooth.continuousOn hε hsys (P.HV N V)
      ((n : ℝ) * P.HV N V) V q h0).const_mul _)
  have hint : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), IntervalIntegrable (fun t =>
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
        2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) volume 0 tf :=
    fun n _ => by
      have h := IntervalIntegrable.sum (st_ctr V ((N : ℝ) ^ M₀)) (fun q _ => cellint n q)
      simpa only [Finset.sum_fn] using h
  -- one cell: the integral over `[0, t_f]` is the integral over the slab `[a, T]`, bounded by `st_line2`
  have hcell : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∀ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      ∫ t in (0 : ℝ)..tf, (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
        2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) ≤
      2 / (V * P.Wr) * (C₃ * logScale N ^ m₃ * Real.sqrt (charge N / P.ε) ^ 2 *
        (P.crowd N V * ssPhi2 c₀ ζ P A entry γ f tf V n q)) := by
    intro n hn q hq
    have ha0 : 0 ≤ (n : ℝ) * P.HV N V := mul_nonneg (Nat.cast_nonneg n) hHV.le
    have haT := st_T2_ge P A entry γ tf V n q hHV.le
    have hTf := (st_T2_le P A entry γ tf V n q hHV.le (hsplit_n n hn)).trans (min_le_right _ _)
    have e1 : ∫ t in (0 : ℝ)..tf, (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
        2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) =
        ∫ t in ((n : ℝ) * P.HV N V)..(st_T2 P A entry γ tf V n q),
          2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t :=
      sh_ii_int h0 ha0 haT hTf
    rw [e1, intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos two_pos (mul_pos hVpos hWr)).le
    have hlat : IsLattice V q := ((st_mem hVpos q).1 hq).1
    exact (h3 N hNN3 hN2 P hP hA tf htf A entry γ f hG n V q hV hLV hV2 hlat
      (hsplit_n n hn)).2.1
  -- the constants
  have hkpos' : 0 < P.k := hkpos
  have hsup : 0 < P.sup N := sup_pos P hN0 hW hp
  have hR0pos : 0 < P.R0 N := sn_R0_pos P N hN2 hp hkpos' hW hWr
  have hcr : 0 ≤ P.crowd N V := crowd_nonneg P hN0 hsup hR0pos hW hVpos.le
  have hX0 : 0 ≤ Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hcr) (mul_pos hWr hVpos).le
  have hnn : 0 ≤ 2 * C₃ * logScale N ^ m₃ * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V)) :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC₃.le) (pow_nonneg hL0 _)) hX0
  have hnn2 : 0 ≤ 2 * C₃ * Cg * logScale N ^ (m₃ + m + 17) :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC₃.le) hCg.le) (pow_nonneg hL0 _)
  have hLs : logScale N ^ (m₃ + m + 17) = logScale N ^ m₃ * logScale N ^ (m + 17) := by
    rw [← pow_add, show m₃ + m + 17 = m₃ + (m + 17) by omega]
  have A1 : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * (P.H / P.HV N V) ≤
      (C₁ ^ 4 + 8 * C₁ ^ 2) * (N : ℝ) ^ (-ν) := by
    have h := sn_4 P N hN2 hc.le hν0 hA hVpos hRfV hV2
    rw [hcnu] at h
    exact h
  have A2 : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
      (P.k * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) ≤ (N : ℝ) ^ (-ν) := by
    have h := sn_5 P N hN2 hc.le hν0 hA hVpos hRfV
    rw [hcnu] at h
    exact h
  have hXZ : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
      (P.k * (P.H / P.HV N V) + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) ≤
      (C₁ ^ 4 + 8 * C₁ ^ 2 + 1) * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    calc Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
          (P.k * (P.H / P.HV N V) + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)
        = P.k * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * (P.H / P.HV N V)) +
          P.k * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
            (P.k * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)) := by ring
      _ ≤ P.k * ((C₁ ^ 4 + 8 * C₁ ^ 2) * (N : ℝ) ^ (-ν)) + P.k * (N : ℝ) ^ (-ν) :=
          add_le_add (mul_le_mul_of_nonneg_left A1 hk0) (mul_le_mul_of_nonneg_left A2 hk0)
      _ = (C₁ ^ 4 + 8 * C₁ ^ 2 + 1) * (N : ℝ) ^ (-ν) * P.k := by ring
      _ ≤ (C₁ ^ 4 + 8 * C₁ ^ 2 + 1) * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) hLn0)
  -- the chain: integral = sum of cells ≤ sum over the slabs and centres ≤ `ss_glob2` ≤ the constants
  rw [intervalIntegral.integral_finsetSum hint]
  calc ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∫ t in (0 : ℝ)..tf,
        ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
          2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0)
      ≤ ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
          2 / (V * P.Wr) * (C₃ * logScale N ^ m₃ * Real.sqrt (charge N / P.ε) ^ 2 *
            (P.crowd N V * ssPhi2 c₀ ζ P A entry γ f tf V n q)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [intervalIntegral.integral_finsetSum (fun q _ => cellint n q)]
        exact Finset.sum_le_sum fun q hq => hcell n hn q hq
    _ = (2 * C₃ * logScale N ^ m₃ * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V))) *
          ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
            ssPhi2 c₀ ζ P A entry γ f tf V n q := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ (2 * C₃ * logScale N ^ m₃ * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V))) *
          (Cg * logScale N ^ (m + 17) * (P.k * (P.H / P.HV N V) +
            P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (hg N hNNg hN4 P hν0 hA tf htf A entry γ f hG V hV hLV hV2) hnn
    _ = (2 * C₃ * Cg * logScale N ^ (m₃ + m + 17)) *
          (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
            (P.k * (P.H / P.HV N V) + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)) := by
        rw [hLs]; ring
    _ ≤ (2 * C₃ * Cg * logScale N ^ (m₃ + m + 17)) *
          ((C₁ ^ 4 + 8 * C₁ ^ 2 + 1) * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) :=
        mul_le_mul_of_nonneg_left hXZ hnn2
    _ = 2 * C₃ * Cg * (C₁ ^ 4 + 8 * C₁ ^ 2 + 1) * logScale N ^ (m₃ + m + 17) * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring

end ChaosF.Proofs
