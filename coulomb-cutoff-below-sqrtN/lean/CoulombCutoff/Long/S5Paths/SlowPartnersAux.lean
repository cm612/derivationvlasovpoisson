module

public import CoulombCutoff.Long.S5Paths.Defs
public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Long.S2Law.Transfer

/-!
# rev3 §5.4: reduction of the path statements to fixed starts (node B.5.9)

Glue shared by `slow_partners_excluded` and `impulse_below_V` (rev3 L1752-1798): the starts
`(U, H, a)` of the path scales form a finite family with polynomially many members
(`scaleFamily`: global `U = L^{-eSlow} 2^k`, local `U = R 2^k`, `a = qΔ + pH`), and `eq:transfer`
(`transfer_g`) turns a bound for the product law `μ_a^{⊗N}` of marks at the start into a bound for
`initialLaw`, up to the stop (where `λ(a) ≤ B p`).

Main declarations: `scaleFamily`, `scaleFamily_card_le`, `mem_scaleFamily`, `initialLaw_scale_union`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The finite family of starts `(U, H, a)` of the path scales (global and local). -/
noncomputable def scaleFamily (r : PathRange) (N : ℕ) (T Δ : ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (Finset.range N).image (fun k => (lScale N ^ (-r.eSlow) * 2 ^ k, (1 : ℝ), (0 : ℝ))) ∪
  ((Finset.range (3 * N)) ×ˢ (Finset.range (⌈T / Δ⌉₊ + 1)) ×ˢ (Finset.range (⌈Δ * N⌉₊ + 1))).image
    (fun x => (r.Rsc N * 2 ^ x.1, r.Rsc N / min (r.Rsc N * 2 ^ x.1) 1,
      (x.2.1 : ℝ) * Δ + (x.2.2 : ℝ) * (r.Rsc N / min (r.Rsc N * 2 ^ x.1) 1)))

/-- `|scaleFamily| ≤ N + 3N (⌈T/Δ⌉ + 1)(⌈ΔN⌉ + 1)`. -/
theorem scaleFamily_card_le (r : PathRange) (N : ℕ) (T Δ : ℝ) :
    (scaleFamily r N T Δ).card ≤ N + 3 * N * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) := by
  unfold scaleFamily
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (by simp)
  · refine Finset.card_image_le.trans ?_
    simp [Finset.card_product]

/-- Every start `(U, H, a)` of a scale with `a ≤ T` belongs to `scaleFamily` (for the two ranges
`stdRange`, `extRange`). -/
theorem mem_scaleFamily {r : PathRange} (hr : r = stdRange ∨ r = extRange) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hΔ : 0 < Δ) (hs : IsPathScale r N T Δ U H a LJ) (haT : a ≤ T) :
    (U, H, a) ∈ scaleFamily r N T Δ := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hRpos : 0 < r.Rsc N := by unfold PathRange.Rsc; positivity
  have hR1 : -42 ≤ r.eR := by rcases hr with rfl | rfl <;> norm_num [stdRange, extRange]
  have hRS : r.eR + r.eSlow ≤ 1 := by rcases hr with rfl | rfl <;> norm_num [stdRange, extRange]
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hLN : lScale N ^ (1 : ℝ) ≤ N := by rw [hNL]; exact mono _ _ (by norm_num)
  have hinv : (r.Rsc N)⁻¹ ≤ N := by
    unfold PathRange.Rsc
    rw [← Real.rpow_neg hL0.le, hNL]
    exact mono _ _ (by linarith)
  rcases hs with ⟨rfl, rfl, -, ⟨k, hk⟩, hUR⟩ | ⟨⟨k, hk⟩, hUN, hH, ⟨q, p, ha, hpH, -⟩, h0, hLJ, -⟩
  · -- global
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 ?_, ?_⟩)
    · have h2k : (2 : ℝ) ^ k ≤ N := by
        have hpos : 0 < lScale N ^ (-r.eSlow) := Real.rpow_pos_of_pos hL0 _
        have h1 : lScale N ^ (-r.eSlow) * 2 ^ k ≤ lScale N ^ r.eR := hk ▸ hUR
        have h2 : (2 : ℝ) ^ k ≤ lScale N ^ r.eR * lScale N ^ r.eSlow := by
          have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0.le r.eSlow)
          have e : lScale N ^ (-r.eSlow) * 2 ^ k * lScale N ^ r.eSlow = 2 ^ k := by
            rw [mul_comm, ← mul_assoc, ← Real.rpow_add hL0]; simp
          rwa [e] at this
        rw [← Real.rpow_add hL0] at h2
        exact h2.trans ((mono _ _ hRS).trans hLN)
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have h3 : ((2 ^ k : ℕ) : ℝ) ≤ N := by push_cast; exact h2k
      have := (Nat.cast_le.1 h3)
      omega
    · rw [hk]
  · -- local
    have hmin0 : 0 < min U 1 := lt_min (by rw [hk]; positivity) one_pos
    have hHge : r.Rsc N ≤ H := by
      rw [hH]; exact le_div_self hRpos.le hmin0 (min_le_right _ _)
    have hH0 : 0 < H := lt_of_lt_of_le hRpos hHge
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(k, q, p), ?_, ?_⟩)
    · rw [Finset.mem_product, Finset.mem_product]
      refine ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩
      · -- k < 3N
        have h2k : (2 : ℝ) ^ k ≤ (N : ℝ) ^ 3 := by
          have h1 : r.Rsc N * 2 ^ k ≤ (N : ℝ) ^ 2 := hk ▸ hUN
          have h2 : (2 : ℝ) ^ k ≤ (N : ℝ) ^ 2 * (r.Rsc N)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hRpos]; linarith
          calc (2 : ℝ) ^ k ≤ (N : ℝ) ^ 2 * (r.Rsc N)⁻¹ := h2
            _ ≤ (N : ℝ) ^ 2 * N := by gcongr
            _ = (N : ℝ) ^ 3 := by ring
        have h3 : (N : ℝ) ^ 3 < 2 ^ (3 * N) := by
          have : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
          calc (N : ℝ) ^ 3 < (2 ^ N) ^ 3 := by gcongr
            _ = 2 ^ (3 * N) := by rw [← pow_mul]; ring_nf
        have := lt_of_le_of_lt h2k h3
        exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      · have hpH0 : 0 ≤ (p : ℝ) * H := by positivity
        have : (q : ℝ) * Δ ≤ T := by linarith
        have h2 : (q : ℝ) ≤ T / Δ := by rw [le_div_iff₀ hΔ]; exact this
        have h3 : (q : ℝ) ≤ ⌈T / Δ⌉₊ := h2.trans (Nat.le_ceil _)
        have : q ≤ ⌈T / Δ⌉₊ := by exact_mod_cast h3
        show q < ⌈T / Δ⌉₊ + 1
        omega
      · have h1 : (p : ℝ) * r.Rsc N < Δ := lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hHge (by positivity)) hpH
        have h2 : (p : ℝ) < Δ * (r.Rsc N)⁻¹ := by
          rw [← div_eq_mul_inv, lt_div_iff₀ hRpos]; exact h1
        have h3 : (p : ℝ) ≤ ⌈Δ * N⌉₊ := by
          refine le_trans h2.le ((mul_le_mul_of_nonneg_left hinv hΔ.le).trans (Nat.le_ceil _))
        have : p ≤ ⌈Δ * N⌉₊ := by exact_mod_cast h3
        show p < ⌈Δ * N⌉₊ + 1
        omega
    · simp only [Prod.mk.injEq]
      refine ⟨hk.symm, ?_, ?_⟩
      · rw [hH, hk]
      · rw [ha, hH, hk]


/-- **Union over the starts and transfer** (rev3 L683-689, L1752-1771): if for every start
`(U, H, a)` of the finite family with `a ∈ [0, T]` the marks at time `a` of the product law
`μ_a^{⊗N}` fall in `S U H a` with probability `≤ E`, then up to the stop the event that for some
scale with `a ≤ ts` the actual marks `Φ_a(Z₀)` lie in `S U H a` has `initialLaw`-measure at most
`|F| e^{B p} E`. -/
theorem initialLaw_scale_union {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} {ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (B Cs Δ : ℝ) (hΔ : 0 < Δ) (S : ℝ → ℝ → ℝ → Set (Config N))
    (E : ℝ)
    (hE : ∀ U H a, (U, H, a) ∈ scaleFamily (rangeOf β) N T Δ → a ∈ Set.Icc (0 : ℝ) T →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
        (S U H a) ≤ ENNReal.ofReal E) :
    initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
          B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ Φ a Z₀ ∈ S U H a} ≤
      ENNReal.ofReal (((scaleFamily (rangeOf β) N T Δ).card : ℝ) *
        (Real.exp (B * pLong β κ N) * E)) := by
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem, hP.T_pos, hP.β_mem, hP.c_pos, hP.κ_mem, hP.datum, hP.mollifier, hP.moll_const⟩
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hN2 := hS.two_le
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  set F := scaleFamily (rangeOf β) N T Δ with hF
  set Ev : ℝ × ℝ × ℝ → Set (Config N) := fun x =>
    {Z₀ | x.2.2 ∈ Set.Icc (0 : ℝ) T ∧ Φ x.2.2 Z₀ ∈ S x.1 x.2.1 x.2.2 ∧
      logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin x.2.2 Z₀ ≤ B * pLong β κ N} with hEv
  have hsub : {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
          B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ Φ a Z₀ ∈ S U H a} ⊆
      ⋃ x ∈ F, Ev x := by
    rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, hmem⟩
    have ha0 : 0 ≤ a := by
      obtain ⟨hH0, -⟩ := scale_exponents hr hN2 hscale
      rcases hscale with ⟨-, rfl, -⟩ | ⟨-, -, -, ⟨q, p, ha, -, -⟩, -⟩
      · exact le_rfl
      · rw [ha]; positivity
    have haT : a ≤ T := hats.trans hts.2
    refine Set.mem_iUnion₂.2 ⟨(U, H, a), mem_scaleFamily hr hN2 hΔ hscale haT, ?_⟩
    exact ⟨⟨ha0, haT⟩, hmem, (hbs a ⟨ha0, hats⟩).1⟩
  refine le_trans (measure_mono hsub) ?_
  refine (measure_biUnion_finset_le F Ev).trans ?_
  have hterm : ∀ x ∈ F, initialLaw fin N (Ev x) ≤ ENNReal.ofReal (Real.exp (B * pLong β κ N) * E) := by
    intro x hx
    by_cases ha : x.2.2 ∈ Set.Icc (0 : ℝ) T
    · have := transfer_g ω T β c κ W n fin ϕ Cg hLD C₀ f φ hLS N hN2 Kε hS.kernel Φ hΦ x.2.2 ha B
        (S x.1 x.2.1 x.2.2)
      refine le_trans (measure_mono ?_) (this.trans ?_)
      · intro Z₀ hZ; exact ⟨hZ.2.1, hZ.2.2⟩
      · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul' le_rfl (hE x.1 x.2.1 x.2.2 hx ha)
    · have : Ev x = ∅ := by
        ext Z₀; simp only [hEv, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => ha h.1
      rw [this, measure_empty]; exact zero_le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]

end CoulombCutoff
