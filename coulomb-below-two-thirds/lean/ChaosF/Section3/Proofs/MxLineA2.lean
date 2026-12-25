module

public import ChaosF.Section3.Proofs.MxLineA

/-! # Part F, Section 3: line test, file A2 (prefix `mx_`): the base estimate `mx_ln_base`

`mx_Good φ v A D` says that all derivatives of order `≤ 3` of `φ` at `v` are bounded by
`A * D ^ i`. It is stable under products (`mx_good_mul`) and under composition with a smooth
outer function (`mx_good_comp`); the scale `D` is chosen as `K₁ * (R/(B'U))`. -/

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- All derivatives of order `≤ 3` of `φ` at `v` are bounded by `A * D ^ i`. -/
def mx_Good (φ : Pos → ℝ) (v : Pos) (A D : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i φ v‖ ≤ A * D ^ i

lemma mx_loc_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Pos} (hv : v ≠ 0)
    (h : Pos → E) (i : ℕ) :
    iteratedFDerivWithin ℝ i h {w : Pos | w ≠ 0} v = iteratedFDeriv ℝ i h v :=
  iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := h) i isOpen_ne hv

lemma mx_good_mul {φ ψ : Pos → ℝ} {v : Pos} (hv : v ≠ 0) {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ {w : Pos | w ≠ 0})
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ {w : Pos | w ≠ 0})
    (hφG : mx_Good φ v A D) (hψG : mx_Good ψ v B D) :
    mx_Good (fun y => φ y * ψ y) v (8 * A * B) D := by
  intro m hm
  have hΩ : UniqueDiffOn ℝ {w : Pos | w ≠ 0} := isOpen_ne.uniqueDiffOn
  have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hφ hψ hΩ (x := v) hv (n := m)
    (by exact_mod_cast le_top)
  simp only [mx_loc_eq hv] at h
  have hC2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  have hsum : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ v‖ * ‖iteratedFDeriv ℝ (m - i) ψ v‖ ≤
        (m.choose i : ℝ) * (A * B) * D ^ m := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hφG i (by omega)
    have h2 := hψG (m - i) (by omega)
    have hC : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
    have key : ‖iteratedFDeriv ℝ i φ v‖ * ‖iteratedFDeriv ℝ (m - i) ψ v‖ ≤
        (A * D ^ i) * (B * D ^ (m - i)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hA (pow_nonneg hD _))
    have e2 : (A * D ^ i) * (B * D ^ (m - i)) = A * B * D ^ m := by
      rw [show (A * D ^ i) * (B * D ^ (m - i)) = A * B * (D ^ i * D ^ (m - i)) by ring,
        ← pow_add, Nat.add_sub_cancel' hi']
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ v‖ * ‖iteratedFDeriv ℝ (m - i) ψ v‖
        = (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i φ v‖ * ‖iteratedFDeriv ℝ (m - i) ψ v‖) := by ring
      _ ≤ (m.choose i : ℝ) * (A * B * D ^ m) := by
          rw [← e2]; exact mul_le_mul_of_nonneg_left key hC
      _ = (m.choose i : ℝ) * (A * B) * D ^ m := by ring
  have h8 : (2 : ℝ) ^ m ≤ 8 := by
    interval_cases m <;> norm_num
  have hnn : 0 ≤ A * B * D ^ m := mul_nonneg (mul_nonneg hA hB) (pow_nonneg hD m)
  calc ‖iteratedFDeriv ℝ m (fun y => φ y * ψ y) v‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ v‖ *
          ‖iteratedFDeriv ℝ (m - i) ψ v‖ := h
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A * B) * D ^ m :=
        Finset.sum_le_sum hsum
    _ = 2 ^ m * (A * B * D ^ m) := by rw [← Finset.sum_mul, ← Finset.sum_mul, hC2]; ring
    _ ≤ 8 * (A * B * D ^ m) := mul_le_mul_of_nonneg_right h8 hnn
    _ = 8 * A * B * D ^ m := by ring

lemma mx_good_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {f : Pos → F}
    {v : Pos} (hv : v ≠ 0) {K D : ℝ} (hD : 0 ≤ D) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {w : Pos | w ≠ 0})
    (hK : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i g (f v)‖ ≤ K)
    (hDf : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f v‖ ≤ D ^ i) :
    mx_Good (fun y => g (f y)) v (6 * |K|) D := by
  intro m hm
  have hΩ : UniqueDiffOn ℝ {w : Pos | w ≠ 0} := isOpen_ne.uniqueDiffOn
  have hc := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := f)
    (s := {w : Pos | w ≠ 0}) (t := Set.univ) (x := v) hg.contDiffOn hf
    (n := m) (by exact_mod_cast le_top) uniqueDiffOn_univ hΩ (mapsTo_univ _ _) hv
    (C := K) (D := D)
    (fun j hj => by rw [iteratedFDerivWithin_univ]; exact hK j (hj.trans hm))
    (fun j h1 h2 => by rw [mx_loc_eq hv]; exact hDf j h1 (h2.trans hm))
  rw [mx_loc_eq hv] at hc
  have hfac : (m.factorial : ℝ) ≤ 6 := by
    interval_cases m <;> norm_num [Nat.factorial]
  have hDm : 0 ≤ D ^ m := pow_nonneg hD m
  calc ‖iteratedFDeriv ℝ m (fun y => g (f y)) v‖ ≤ (m.factorial : ℝ) * K * D ^ m := hc
    _ ≤ 6 * |K| * D ^ m := by
        apply mul_le_mul_of_nonneg_right _ hDm
        calc (m.factorial : ℝ) * K ≤ (m.factorial : ℝ) * |K| :=
              mul_le_mul_of_nonneg_left (le_abs_self K) (Nat.cast_nonneg _)
          _ ≤ 6 * |K| := mul_le_mul_of_nonneg_right hfac (abs_nonneg K)

/-- `id` on `Pos` has vanishing derivatives of order `≥ 2`. -/
lemma mx_id_iter_succ (n : ℕ) (hn : n ≠ 0) (v : Pos) :
    iteratedFDeriv ℝ (n + 1) (fun y : Pos => y) v = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  have hf : (fun z : Pos => fderiv ℝ (fun y : Pos => y) z) = fun _ => ContinuousLinearMap.id ℝ Pos :=
    funext fun z => fderiv_id
  rw [hf, iteratedFDeriv_const_of_ne hn]
  simp

lemma mx_idn1 (v : Pos) : ‖iteratedFDeriv ℝ 1 (fun y : Pos => y) v‖ = 1 := by
  rw [norm_iteratedFDeriv_one, show (fun y : Pos => y) = id from rfl, fderiv_id]
  simp

/-- The norm square `‖y‖²/U²` has derivatives `≤ D^i` (`1 ≤ i ≤ 3`) at `v`. -/
lemma mx_q_good {U : ℝ} (hU : 0 < U) {v : Pos} (hv1 : ‖v‖ ≤ 4 * U) {D : ℝ} (hD0 : 0 ≤ D)
    (hD1 : 8 / U ≤ D) (i : ℕ) (h1 : 1 ≤ i) (h3 : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2 / U ^ 2) v‖ ≤ D ^ i := by
  have hφs : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => inner ℝ y y) :=
    contDiff_id.inner ℝ contDiff_id
  have hq : (fun y : Pos => ‖y‖ ^ 2 / U ^ 2) = fun y => (U ^ 2)⁻¹ • inner ℝ y y := by
    funext y
    rw [real_inner_self_eq_norm_sq, smul_eq_mul, div_eq_inv_mul]
  have hbil := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) (f := fun y : Pos => y) (g := fun y : Pos => y)
    contDiff_id contDiff_id v (n := i) (by exact_mod_cast le_top) (norm_innerSL_le ℝ)
  have hinn : ∀ y : Pos, (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) y y = inner ℝ y y := fun y => by simp
  simp only [hinn] at hbil
  have h2 : iteratedFDeriv ℝ 2 (fun y : Pos => y) v = 0 := mx_id_iter_succ 1 one_ne_zero v
  have h3' : iteratedFDeriv ℝ 3 (fun y : Pos => y) v = 0 := mx_id_iter_succ 2 two_ne_zero v
  have hφsm : ContDiffAt ℝ ((i : ℕ∞) : WithTop ℕ∞) (fun y : Pos => inner ℝ y y) v :=
    hφs.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [hq, iteratedFDeriv_const_smul_apply' hφsm, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (U ^ 2)⁻¹)]
  have hD2 : (8 / U) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD1 2
  have e64 : (8 / U) ^ 2 = 64 * (U ^ 2)⁻¹ := by
    field_simp
    ring
  interval_cases i
  · have hS : ‖iteratedFDeriv ℝ 1 (fun y : Pos => inner ℝ y y) v‖ ≤ 2 * ‖v‖ := by
      refine hbil.trans (le_of_eq ?_)
      simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero]
      ring
    calc (U ^ 2)⁻¹ * ‖iteratedFDeriv ℝ 1 (fun y : Pos => inner ℝ y y) v‖
        ≤ (U ^ 2)⁻¹ * (2 * ‖v‖) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (U ^ 2)⁻¹ * (8 * U) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 / U := by field_simp
      _ ≤ D := hD1
      _ = D ^ 1 := (pow_one D).symm
  · have hS : ‖iteratedFDeriv ℝ 2 (fun y : Pos => inner ℝ y y) v‖ ≤ 2 := by
      refine hbil.trans (le_of_eq ?_)
      simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero, h2]
    calc (U ^ 2)⁻¹ * ‖iteratedFDeriv ℝ 2 (fun y : Pos => inner ℝ y y) v‖
        ≤ (U ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (U ^ 2)⁻¹ * 64 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (8 / U) ^ 2 := by rw [e64]; ring
      _ ≤ D ^ 2 := hD2
  · have hS : ‖iteratedFDeriv ℝ 3 (fun y : Pos => inner ℝ y y) v‖ ≤ 0 := by
      refine hbil.trans (le_of_eq ?_)
      simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero, h2, h3']
    calc (U ^ 2)⁻¹ * ‖iteratedFDeriv ℝ 3 (fun y : Pos => inner ℝ y y) v‖
        ≤ (U ^ 2)⁻¹ * 0 := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 0 := by ring
      _ ≤ D ^ 3 := pow_nonneg hD0 3

/-- Scaling inequality for the chain rule: `B'⁻¹ C R (4/U)^i ≤ (K₁ R/(B'U))^i`. -/
lemma mx_pow_key {C K₁ R B' U : ℝ} (hC : 0 ≤ C) (hU : 0 < U) (hB : 0 < B') (hBR : B' ≤ R)
    (hK : 4 * (C + 1) ≤ K₁) (j : ℕ) :
    B'⁻¹ * (C * R * (4 / U) ^ (j + 1)) ≤ (K₁ * (R / (B' * U))) ^ (j + 1) := by
  have hR : 0 ≤ R := le_trans hB.le hBR
  have hK₁ : 0 ≤ K₁ := by linarith
  have hB0 : B' ≠ 0 := hB.ne'
  have hU0 : U ≠ 0 := hU.ne'
  have hRB : 1 ≤ R / B' := (one_le_div hB).2 hBR
  have hs : 0 < 1 / U := one_div_pos.2 hU
  have hRBn : 0 ≤ R / B' := div_nonneg hR hB.le
  have hρ : R / (B' * U) = (R / B') * (1 / U) := by
    field_simp
  have h4 : (4 / U) ^ (j + 1) = 4 ^ (j + 1) * (1 / U) ^ (j + 1) := by
    rw [← mul_pow]; ring_nf
  have hLHS : B'⁻¹ * (C * R * (4 / U) ^ (j + 1)) = C * 4 ^ (j + 1) * (B'⁻¹ * R * (1 / U) ^ (j + 1)) := by
    rw [h4]; ring
  have hR0 : 0 ≤ B'⁻¹ * R * (1 / U) ^ (j + 1) :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 hB.le) hR) (pow_nonneg hs.le _)
  have hpow1 : (R / B') * (1 / U) ^ (j + 1) ≤ (R / B') ^ (j + 1) * (1 / U) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hRB (by omega)) (pow_nonneg hs.le _)
  have hBR' : B'⁻¹ * R * (1 / U) ^ (j + 1) = (R / B') * (1 / U) ^ (j + 1) := by
    field_simp
  have hC1 : C ≤ (C + 1) ^ (j + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have hK4 : C * 4 ^ (j + 1) ≤ K₁ ^ (j + 1) := by
    have h1 : (4 * (C + 1)) ^ (j + 1) ≤ K₁ ^ (j + 1) :=
      pow_le_pow_left₀ (by linarith) hK _
    have h2 : (4 : ℝ) ^ (j + 1) * C ≤ 4 ^ (j + 1) * (C + 1) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left hC1 (by positivity)
    rw [mul_pow] at h1
    nlinarith
  rw [hLHS, mul_pow, hρ, mul_pow, hBR']
  calc C * 4 ^ (j + 1) * ((R / B') * (1 / U) ^ (j + 1))
      ≤ K₁ ^ (j + 1) * ((R / B') * (1 / U) ^ (j + 1)) := by
        exact mul_le_mul_of_nonneg_right hK4 (mul_nonneg hRBn (pow_nonneg hs.le _))
    _ ≤ K₁ ^ (j + 1) * ((R / B') ^ (j + 1) * (1 / U) ^ (j + 1)) := by
        exact mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hK₁ _)

lemma mx_sig_contDiffAt (x : Pos) {v : Pos} (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => mx_sig x w) v :=
  contDiffAt_const.inner ℝ (mx_N_contDiffAt hv)

lemma mx_p_contDiffAt (x : Pos) {v : Pos} (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => mx_p x w) v := by
  unfold mx_p
  exact contDiffAt_const.sub ((mx_sig_contDiffAt x hv).smul (mx_N_contDiffAt hv))

lemma mx_smul_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pos → E} {v : Pos}
    (hfa : ContDiffAt ℝ (⊤ : ℕ∞) f v) (c : ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => c • f y) v‖ = |c| * ‖iteratedFDeriv ℝ i f v‖ := by
  have hfi : ContDiffAt ℝ ((i : ℕ∞) : WithTop ℕ∞) f v := hfa.of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_const_smul_apply' hfi, norm_smul, Real.norm_eq_abs]

lemma mx_vinv_le {v : Pos} {U : ℝ} (hU : 0 < U) (h : U / 4 ≤ ‖v‖) (i : ℕ) :
    (‖v‖ ^ i)⁻¹ ≤ (4 / U) ^ i := by
  have hpos : 0 < U / 4 := div_pos hU (by norm_num)
  have h' : ‖v‖⁻¹ ≤ 4 / U := by
    rw [← inv_div U 4]
    exact inv_anti₀ hpos h
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) h' i

lemma mx_bnd_aux {C₂ X R w w' : ℝ} (h1 : C₂ ≤ |C₂|) (hX : 0 ≤ X) (hXR : X ≤ R) (hw : 0 ≤ w)
    (hww : w ≤ w') : C₂ * X * w ≤ |C₂| * R * w' := by
  have hR : 0 ≤ R := le_trans hX hXR
  calc C₂ * X * w ≤ |C₂| * X * w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hX) hw
    _ ≤ |C₂| * R * w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXR (abs_nonneg _)) hw
    _ ≤ |C₂| * R * w' := mul_le_mul_of_nonneg_left hww (mul_nonneg (abs_nonneg _) hR)

/-- (l3) base estimate: derivatives in `v` of `r(‖v‖²/U²)·O(B'⁻¹ p)·a(σ/hh)·b(σ/B')`. -/
theorem mx_ln_base (K : ℝ) (r a b : ℝ → ℝ) (O : Pos → ℝ)
    (hr : ContDiff ℝ (⊤ : ℕ∞) r) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hO : ContDiff ℝ (⊤ : ℕ∞) O)
    (hrK : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i r y‖ ≤ K)
    (haK : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i a y‖ ≤ K)
    (hbK : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i b y‖ ≤ K)
    (hOK : ∀ i : ℕ, i ≤ 3 → ∀ y : Pos, ‖iteratedFDeriv ℝ i O y‖ ≤ K) :
    ∃ C : ℝ, ∀ (U B' hh R : ℝ), 0 < U → 0 < B' → B' ≤ hh → B' ≤ R →
      ∀ (x v : Pos), ‖x‖ ≤ R → U / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 * U → ∀ m : ℕ, m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun v' : Pos => r (‖v'‖ ^ 2 / U ^ 2) * O (B'⁻¹ • mx_p x v') *
          a (mx_sig x v' / hh) * b (mx_sig x v' / B')) v‖ ≤ C * (R / (B' * U)) ^ m := by
  obtain ⟨C₂, hC₂⟩ := mx_ln_sp_bound
  refine ⟨8 * (8 * (8 * (6 * |K|) * (6 * |K|)) * (6 * |K|)) * (6 * |K|) * (8 * (|C₂| + 2)) ^ 3,
    fun U B' hh R hU hB hBhh hBR x v hx hvL hvU m hm => ?_⟩
  have hv : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hvL
    linarith
  have hR : 0 ≤ R := le_trans (norm_nonneg x) hx
  have hK₁ : 4 * (|C₂| + 1) ≤ 8 * (|C₂| + 2) := by linarith [abs_nonneg C₂]
  have hK₁8 : (8 : ℝ) ≤ 8 * (|C₂| + 2) := by linarith [abs_nonneg C₂]
  set K₁ : ℝ := 8 * (|C₂| + 2) with hK₁def
  set ρ : ℝ := R / (B' * U) with hρdef
  have hρ0 : 0 ≤ ρ := div_nonneg hR (mul_pos hB hU).le
  have hD0 : 0 ≤ K₁ * ρ := mul_nonneg (by linarith) hρ0
  have hρU : 1 / U ≤ ρ := by
    rw [hρdef, div_le_div_iff₀ hU (mul_pos hB hU)]
    nlinarith
  have hD1 : 8 / U ≤ K₁ * ρ := by
    have h8U : 8 / U = 8 * (1 / U) := by ring
    rw [h8U]
    have : 8 * (1 / U) ≤ K₁ * (1 / U) := mul_le_mul_of_nonneg_right hK₁8 (by positivity)
    nlinarith [one_div_pos.2 hU]
  -- the bounds on the four inner functions
  have hqs : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖ ^ 2 / U ^ 2) :=
    (contDiff_norm_sq ℝ).div_const _
  have hpOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_p x y) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_p_contDiffAt x hw).contDiffWithinAt
  have hsOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_sig x y) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_sig_contDiffAt x hw).contDiffWithinAt
  have hpA : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => mx_p x w) v := mx_p_contDiffAt x hv
  have hsA : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => mx_sig x w) v := mx_sig_contDiffAt x hv
  have hF1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => r (‖y‖ ^ 2 / U ^ 2)) {w : Pos | w ≠ 0} :=
    (hr.comp hqs).contDiffOn
  have hF2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => O (B'⁻¹ • mx_p x y)) {w : Pos | w ≠ 0} :=
    hO.comp_contDiffOn (hpOn.const_smul B'⁻¹)
  have hF3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => a (mx_sig x y / hh)) {w : Pos | w ≠ 0} :=
    ha.comp_contDiffOn (hsOn.div_const hh)
  have hF4 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => b (mx_sig x y / B')) {w : Pos | w ≠ 0} :=
    hb.comp_contDiffOn (hsOn.div_const B')
  -- the Good bounds
  have hG1 : mx_Good (fun y : Pos => r (‖y‖ ^ 2 / U ^ 2)) v (6 * |K|) (K₁ * ρ) :=
    mx_good_comp hv hD0 hr hqs.contDiffOn (fun i hi => hrK i hi _)
      (fun i h1 h3 => mx_q_good hU hvU hD0 hD1 i h1 h3)
  have hG2 : mx_Good (fun y : Pos => O (B'⁻¹ • mx_p x y)) v (6 * |K|) (K₁ * ρ) := by
    refine mx_good_comp hv hD0 hO (hpOn.const_smul B'⁻¹) (fun i hi => hOK i hi _) ?_
    intro i h1 h3
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [mx_smul_norm hpA]
    have hpb := (hC₂ x v hv (j + 1) h3).2
    have hinv := mx_vinv_le hU hvL (j + 1)
    have hB'i : |B'⁻¹| = B'⁻¹ := abs_of_pos (inv_pos.2 hB)
    rw [hB'i]
    calc B'⁻¹ * ‖iteratedFDeriv ℝ (j + 1) (fun w => mx_p x w) v‖
        ≤ B'⁻¹ * (|C₂| * R * (4 / U) ^ (j + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hB.le)
          exact le_trans hpb (mx_bnd_aux (le_abs_self C₂) (norm_nonneg x) hx
            (inv_nonneg.2 (by positivity)) hinv)
      _ ≤ (K₁ * ρ) ^ (j + 1) := mx_pow_key (abs_nonneg C₂) hU hB hBR hK₁ j
  have hG3 : mx_Good (fun y : Pos => a (mx_sig x y / hh)) v (6 * |K|) (K₁ * ρ) := by
    refine mx_good_comp hv hD0 ha (hsOn.div_const hh) (fun i hi => haK i hi _) ?_
    intro i h1 h3
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e3 : (fun y : Pos => mx_sig x y / hh) = fun y => hh⁻¹ • mx_sig x y :=
      funext fun y => by rw [smul_eq_mul, div_eq_inv_mul]
    rw [e3, mx_smul_norm hsA]
    have hsb := (hC₂ x v hv (j + 1) h3).1
    have hinv := mx_vinv_le hU hvL (j + 1)
    have hhi : |hh⁻¹| = hh⁻¹ := abs_of_pos (inv_pos.2 (lt_of_lt_of_le hB hBhh))
    rw [hhi]
    have hle : hh⁻¹ ≤ B'⁻¹ := inv_anti₀ hB hBhh
    calc hh⁻¹ * ‖iteratedFDeriv ℝ (j + 1) (fun w => mx_sig x w) v‖
        ≤ B'⁻¹ * (|C₂| * R * (4 / U) ^ (j + 1)) :=
          mul_le_mul hle (le_trans hsb (mx_bnd_aux (le_abs_self C₂) (norm_nonneg x) hx
            (inv_nonneg.2 (by positivity)) hinv)) (norm_nonneg _) (inv_nonneg.2 hB.le)
      _ ≤ (K₁ * ρ) ^ (j + 1) := mx_pow_key (abs_nonneg C₂) hU hB hBR hK₁ j
  have hG4 : mx_Good (fun y : Pos => b (mx_sig x y / B')) v (6 * |K|) (K₁ * ρ) := by
    refine mx_good_comp hv hD0 hb (hsOn.div_const B') (fun i hi => hbK i hi _) ?_
    intro i h1 h3
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e4 : (fun y : Pos => mx_sig x y / B') = fun y => B'⁻¹ • mx_sig x y :=
      funext fun y => by rw [smul_eq_mul, div_eq_inv_mul]
    rw [e4, mx_smul_norm hsA]
    have hsb := (hC₂ x v hv (j + 1) h3).1
    have hinv := mx_vinv_le hU hvL (j + 1)
    have hBi : |B'⁻¹| = B'⁻¹ := abs_of_pos (inv_pos.2 hB)
    rw [hBi]
    calc B'⁻¹ * ‖iteratedFDeriv ℝ (j + 1) (fun w => mx_sig x w) v‖
        ≤ B'⁻¹ * (|C₂| * R * (4 / U) ^ (j + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hB.le)
          exact le_trans hsb (mx_bnd_aux (le_abs_self C₂) (norm_nonneg x) hx
            (inv_nonneg.2 (by positivity)) hinv)
      _ ≤ (K₁ * ρ) ^ (j + 1) := mx_pow_key (abs_nonneg C₂) hU hB hBR hK₁ j
  have hA : (0 : ℝ) ≤ 6 * |K| := by positivity
  have hA2 : (0 : ℝ) ≤ 8 * (6 * |K|) * (6 * |K|) := by positivity
  have hA3 : (0 : ℝ) ≤ 8 * (8 * (6 * |K|) * (6 * |K|)) * (6 * |K|) := by positivity
  have hF12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => r (‖y‖ ^ 2 / U ^ 2) * O (B'⁻¹ • mx_p x y))
      {w : Pos | w ≠ 0} := hF1.mul hF2
  have hF123 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : Pos => r (‖y‖ ^ 2 / U ^ 2) * O (B'⁻¹ • mx_p x y) * a (mx_sig x y / hh))
      {w : Pos | w ≠ 0} := hF12.mul hF3
  have P12 := mx_good_mul (φ := fun y : Pos => r (‖y‖ ^ 2 / U ^ 2))
    (ψ := fun y : Pos => O (B'⁻¹ • mx_p x y)) hv hA hA hD0 hF1 hF2 hG1 hG2
  have P123 := mx_good_mul (φ := fun y : Pos => r (‖y‖ ^ 2 / U ^ 2) * O (B'⁻¹ • mx_p x y))
    (ψ := fun y : Pos => a (mx_sig x y / hh)) hv hA2 hA hD0 hF12 hF3 P12 hG3
  have P1234 := mx_good_mul (φ := fun y : Pos => r (‖y‖ ^ 2 / U ^ 2) * O (B'⁻¹ • mx_p x y) *
      a (mx_sig x y / hh)) (ψ := fun y : Pos => b (mx_sig x y / B')) hv hA3 hA hD0 hF123 hF4 P123 hG4
  have hfin := P1234 m hm
  have hK3 : K₁ ^ m ≤ K₁ ^ 3 := pow_le_pow_right₀ (by linarith) hm
  have hCA : (0 : ℝ) ≤ 8 * (8 * (8 * (6 * |K|) * (6 * |K|)) * (6 * |K|)) * (6 * |K|) := by positivity
  calc ‖iteratedFDeriv ℝ m (fun v' : Pos => r (‖v'‖ ^ 2 / U ^ 2) * O (B'⁻¹ • mx_p x v') *
          a (mx_sig x v' / hh) * b (mx_sig x v' / B')) v‖
      ≤ 8 * (8 * (8 * (6 * |K|) * (6 * |K|)) * (6 * |K|)) * (6 * |K|) * (K₁ * ρ) ^ m := hfin
    _ = 8 * (8 * (8 * (6 * |K|) * (6 * |K|)) * (6 * |K|)) * (6 * |K|) * K₁ ^ m * ρ ^ m := by
        rw [mul_pow]; ring
    _ ≤ 8 * (8 * (8 * (6 * |K|) * (6 * |K|)) * (6 * |K|)) * (6 * |K|) * K₁ ^ 3 * ρ ^ m := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK3 hCA) (pow_nonneg hρ0 m)

end ChaosF.Proofs
