module

public import CoulombCutoff.Long.S4Pair.ShortAverageDelete
public import CoulombCutoff.Long.S2Law.Transfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Transfer of block-start sparsity for rev3 §4.7

The sparse reference graph is tested on the actual, unshifted marks at deterministic block starts.
The likelihood cutoff is checked only at those starts. Finite union gives a bound for the actual
law; the event that the test fails at some start prior to a stop is a subset. Neither the
configuration event nor the pathwise stopping event needs a measurability proof: the transfer and
the finite union hold for outer measures. No closeness-to-reference hypothesis is used here.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Transfer a uniform exponential reference-product estimate at finitely many deterministic
times. Only starts in `[0,T]` and before the given likelihood threshold are tested. -/
theorem shortAvg_finite_transfer {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {A B : ℝ} {ι : Type*} (F : Finset ι) (b : ι → ℝ)
    (S : ι → Set (Config N))
    (hE : ∀ i ∈ F, b i ∈ Set.Icc (0 : ℝ) T →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) (b i)) (S i) ≤
        ENNReal.ofReal (Real.exp (-(A * pLong β κ N)))) :
    initialLaw fin N {Z₀ | ∃ i ∈ F, b i ∈ Set.Icc (0 : ℝ) T ∧
        logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin (b i) Z₀ ≤ B * pLong β κ N ∧
        Φ (b i) Z₀ ∈ S i} ≤
      ENNReal.ofReal ((F.card : ℝ) * Real.exp ((B - A) * pLong β κ N)) := by
  have hD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem, hP.T_pos, hP.β_mem, hP.c_pos, hP.κ_mem, hP.datum, hP.mollifier, hP.moll_const⟩
  have hSol : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  let Ev : ι → Set (Config N) := fun i =>
    {Z₀ | b i ∈ Set.Icc (0 : ℝ) T ∧
      logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin (b i) Z₀ ≤ B * pLong β κ N ∧
      Φ (b i) Z₀ ∈ S i}
  have hsub : {Z₀ | ∃ i ∈ F, b i ∈ Set.Icc (0 : ℝ) T ∧
      logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin (b i) Z₀ ≤ B * pLong β κ N ∧
      Φ (b i) Z₀ ∈ S i} ⊆ ⋃ i ∈ F, Ev i := by
    rintro Z₀ ⟨i, hi, hZ⟩
    exact Set.mem_iUnion₂.2 ⟨i, hi, hZ⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le F Ev).trans ?_)
  have hterm : ∀ i ∈ F, initialLaw fin N (Ev i) ≤
      ENNReal.ofReal (Real.exp ((B - A) * pLong β κ N)) := by
    intro i hi
    by_cases hbi : b i ∈ Set.Icc (0 : ℝ) T
    · have htr := transfer_g ω T β c κ W n fin ϕ Cg hD C₀ f φ hSol N hS.two_le Kε
        hS.kernel Φ hΦ (b i) hbi B (S i)
      refine le_trans (measure_mono ?_) (htr.trans ?_)
      · intro Z h
        exact ⟨h.2.2, h.2.1⟩
      · rw [sub_mul, sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul' le_rfl (hE i hi hbi)
    · have hEmpty : Ev i = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro Z₀ hZ
        exact hbi hZ.1
      rw [hEmpty, measure_empty]
      exact zero_le
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

/-- At deterministic block starts reached before a likelihood stop, sparsity fails with actual-law
outer measure at most the number of tested blocks times `exp(-p)`.
A stronger stopping predicate (e.g. simultaneous phase-space closeness) can be imposed by
monotonicity. -/
theorem shortAvgVp_block_delete_transfer {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cr Cd : ℝ} (hr : 0 < Cr) (hd : 0 < Cd) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
      {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ {Φ : ℝ → Config N → Config N}, IsParticleFlow Kε Φ →
      ∀ {ι : Type*} (F : Finset ι) (b J : ι → ℝ),
      (∀ i ∈ F, b i ∈ Set.Icc (0 : ℝ) T → 0 ≤ J i ∧ b i + J i ≤ T + 1 ∧
        J i ≤ 2 * lScale N ^ (-(13 : ℝ))) →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
        (∀ t ∈ Set.Icc (0 : ℝ) ts,
          logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N) ∧
        ∃ i ∈ F, b i ∈ Set.Icc (0 : ℝ) ts ∧
          ¬ ShortAvgSparseRows (shortAvgBlockVisit (shortAvgRefPos φ (b i)) (J i)
            (Cd * lScale N ^ (11 / 10 : ℝ)) (Cr * lScale N ^ (-(20 : ℝ))))
            (lScale N ^ (1 / 10 : ℝ)) C (pLong β κ N) (Φ (b i) Z₀)} ≤
        ENNReal.ofReal ((F.card : ℝ) * Real.exp (-pLong β κ N)) := by
  obtain ⟨C, hC, N₀, hdelete⟩ := shortAvgVp_block_delete hP hr hd (A := B + 1)
  refine ⟨C, hC, N₀, ?_⟩
  intro f φ N Kε ob hS hN Φ hΦ ι F b J hJ
  let S : ι → Set (Config N) := fun i =>
    {Z | ¬ ShortAvgSparseRows (shortAvgBlockVisit (shortAvgRefPos φ (b i)) (J i)
      (Cd * lScale N ^ (11 / 10 : ℝ)) (Cr * lScale N ^ (-(20 : ℝ))))
      (lScale N ^ (1 / 10 : ℝ)) C (pLong β κ N) Z}
  have hE i (hi : i ∈ F) (hbi : b i ∈ Set.Icc (0 : ℝ) T) :
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) (b i)) (S i) ≤
        ENNReal.ofReal (Real.exp (-((B + 1) * pLong β κ N))) := by
    obtain ⟨hJ₀, hJT, hJscale⟩ := hJ i hi hbi
    exact hdelete hS hN hbi hJ₀ hJT hJscale
  have htr := shortAvg_finite_transfer hP hS hΦ F b S (B := B) hE
  have hA : B - (B + 1) = -1 := by ring
  rw [hA, neg_one_mul] at htr
  refine (measure_mono ?_).trans htr
  rintro Z₀ ⟨ts, hts, hstop, i, hi, hbi, hbad⟩
  exact ⟨i, hi, ⟨hbi.1, hbi.2.trans hts.2⟩, hstop (b i) hbi, hbad⟩

open Filter in
/-- A polynomial number of blocks times `exp(-p)` is smaller than any negative power of `N`.
This reusable form only requires the block-cardinality estimate, not the particular mesh. -/
theorem shortAvg_block_union_negligible {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 ≤ κ)
    (q D K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ M : ℕ, (M : ℝ) ≤ K * (N : ℝ) ^ q →
      (M : ℝ) * Real.exp (-pLong β κ N) ≤ K * (N : ℝ) ^ (-D) := by
  let s : ℝ := 11 * (q + D)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp tendsto_natCast_atTop_atTop)
  have hsmall : ∀ᶠ N : ℕ in atTop,
      ((N : ℝ) ^ (1 / 11 : ℝ)) ^ s *
        Real.exp (-(1 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ)) ≤ 1 :=
    (he.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hsmall.and (eventually_ge_atTop 1))
  refine ⟨N₀, ?_⟩
  intro N hN M hM
  obtain ⟨hh, hn⟩ := hN₀ N hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < N := by positivity
  have hL : 1 ≤ lScale N := Real.one_le_rpow hn1 (by norm_num)
  have ha : (42 / 11 : ℝ) ≤ aExp β κ := by
    have hy : 0 ≤ yExp β := by unfold yExp; linarith
    have hz : aStar β ≤ aZero β := le_max_left _ _
    unfold aExp aStar at *
    linarith
  have hp : (N : ℝ) ^ (1 / 11 : ℝ) ≤ pLong β κ N := by
    have hrepr : lScale N ^ (42 / 11 : ℝ) = (N : ℝ) ^ (1 / 11 : ℝ) := by
      rw [lScale, ← Real.rpow_mul hn0.le]
      congr 1
      norm_num
    rw [← hrepr, pLong]
    exact Real.rpow_le_rpow_of_exponent_le hL ha
  have hew : ((N : ℝ) ^ (1 / 11 : ℝ)) ^ s = (N : ℝ) ^ (q + D) := by
    rw [← Real.rpow_mul hn0.le]
    congr 1
    dsimp [s]
    ring
  rw [hew, neg_one_mul] at hh
  have hq : (N : ℝ) ^ q * Real.exp (-(N : ℝ) ^ (1 / 11 : ℝ)) ≤ (N : ℝ) ^ (-D) := by
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ (N : ℝ) ^ (-D) by positivity)
    rw [one_mul, mul_right_comm, ← Real.rpow_add hn0] at hh'
    rwa [show q + D + -D = q by ring] at hh'
  calc (M : ℝ) * Real.exp (-pLong β κ N)
      ≤ (K * (N : ℝ) ^ q) * Real.exp (-pLong β κ N) :=
        mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
    _ ≤ (K * (N : ℝ) ^ q) * Real.exp (-(N : ℝ) ^ (1 / 11 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hp)) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq hK

/-- Deterministic mesh of block starts in `[0,T]`, with the last, possibly incomplete, block. -/
noncomputable def shortAvgBlockIndices (T h : ℝ) : Finset ℕ :=
  Finset.range (⌊T / h⌋₊ + 1)

theorem shortAvgBlockIndices_start {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h) {i : ℕ}
    (hi : i ∈ shortAvgBlockIndices T h) : (i : ℝ) * h ∈ Set.Icc (0 : ℝ) T := by
  refine ⟨by positivity, (le_div_iff₀ hh).1 ?_⟩
  have hi' : i ≤ ⌊T / h⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  exact (by exact_mod_cast hi' : (i : ℝ) ≤ ⌊T / h⌋₊).trans (Nat.floor_le (div_nonneg hT hh.le))

theorem shortAvgBlockIndices_cover {T h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∃ i ∈ shortAvgBlockIndices T h, t ∈ Set.Icc ((i : ℝ) * h) (((i : ℝ) + 1) * h) := by
  let i := ⌊t / h⌋₊
  have hi : i ≤ ⌊T / h⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)
  exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi),
    (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg ht.1 hh.le)),
    ((div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (t / h))).le⟩

/-- For step `h=L^{-13}` there are at most `(T+1)N` block starts. -/
theorem shortAvgBlockIndices_card {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    ((shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ)))).card : ℝ) ≤ (T + 1) * N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by positivity
  have hL : 0 < lScale N := Real.rpow_pos_of_pos hn0 _
  have hneg : lScale N ^ (-(13 : ℝ)) = ((N : ℝ) ^ (13 / 42 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hL.le, lScale, ← Real.rpow_mul hn0.le]
    congr 2
    norm_num
  have hpos : 0 < lScale N ^ (-(13 : ℝ)) := Real.rpow_pos_of_pos hL _
  have hcap : T / lScale N ^ (-(13 : ℝ)) ≤ T * N := by
    rw [hneg, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (13 / 42 : ℝ) ≤ 1))) hT
  rw [shortAvgBlockIndices, Finset.card_range, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (div_nonneg hT hpos.le)]

/-- For the canonical mesh `[ih,(i+1)h]`, `h=L^{-13}`, test reference visits through
`ih+2h`. Outside probability `(T+1)N^{-D}`, all tested blocks reached by a likelihood-stopped
trajectory have the desired sparse graph. No graph condition is imposed after the stop. -/
theorem shortAvgVp_block_mesh_transfer {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cr Cd : ℝ} (hr : 0 < Cr) (hd : 0 < Cd) (B D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
      {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ {Φ : ℝ → Config N → Config N}, IsParticleFlow Kε Φ →
      let h := lScale N ^ (-(13 : ℝ))
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
        (∀ t ∈ Set.Icc (0 : ℝ) ts,
          logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N) ∧
        ∃ i ∈ shortAvgBlockIndices T h, (i : ℝ) * h ∈ Set.Icc (0 : ℝ) ts ∧
          ¬ ShortAvgSparseRows (shortAvgBlockVisit (shortAvgRefPos φ ((i : ℝ) * h)) (2 * h)
            (Cd * lScale N ^ (11 / 10 : ℝ)) (Cr * lScale N ^ (-(20 : ℝ))))
            (lScale N ^ (1 / 10 : ℝ)) C (pLong β κ N) (Φ ((i : ℝ) * h) Z₀)} ≤
        ENNReal.ofReal ((T + 1) * (N : ℝ) ^ (-D)) := by
  let K := T + 1
  have hK : 0 ≤ K := by dsimp [K]; linarith [hP.T_pos]
  obtain ⟨C, hC, N₁, htfr⟩ := shortAvgVp_block_delete_transfer hP hr hd B
  obtain ⟨N₂, hnegl⟩ := shortAvg_block_union_negligible hP.β_mem.1 hP.κ_mem.1.le 1 D K hK
  have hhEv : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-(13 / 42 : ℝ)) < 1 / 2 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 42)).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N₃, hsmall⟩ := Filter.eventually_atTop.1 hhEv
  refine ⟨C, hC, max (max N₁ N₂) N₃, ?_⟩
  intro f φ N Kε ob hS hN Φ hΦ
  let h := lScale N ^ (-(13 : ℝ))
  have hN₁ := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) hN
  have hN₂ := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) hN
  have hN₃ := le_trans (le_max_right _ N₃) hN
  have hn : 1 ≤ N := le_trans (by decide : 1 ≤ 2) hS.two_le
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh_eq : h = (N : ℝ) ^ (-(13 / 42 : ℝ)) := by
    dsimp [h, lScale]
    rw [← Real.rpow_mul hn0.le]
    congr 1
    norm_num
  have hh : 0 < h := by rw [hh_eq]; positivity
  have hh_small : 2 * h ≤ 1 := by rw [hh_eq]; linarith [hsmall N hN₃]
  let F := shortAvgBlockIndices T h
  have hc : (F.card : ℝ) ≤ K * (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact shortAvgBlockIndices_card hP.T_pos.le hn
  have htr := htfr hS hN₁ hΦ F (fun i => (i : ℝ) * h) (fun _ => 2 * h)
    (fun i hi hbi => ⟨by positivity, by linarith [hbi.2], le_rfl⟩)
  exact htr.trans (ENNReal.ofReal_le_ofReal (hnegl N hN₂ F.card hc))

end CoulombCutoff
