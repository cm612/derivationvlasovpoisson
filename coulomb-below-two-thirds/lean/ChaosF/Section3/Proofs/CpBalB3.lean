module

public import ChaosF.Section3.Proofs.CpBalA
public import ChaosF.Section3.Proofs.CpBalB2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Part F, Section 3: integrability of a function with a one-sided derivative bound
(FILE CpBalB3, prefix `cp_`)

Abstract lemmas used for the integrability of the balance terms. `cp_mono_aux`: a function
continuous on `[p, q]` whose derivative is nonnegative off a finite set is monotone.
`cp_L1`: if `F` is continuous on `[p, q]`, has derivative `G u` off a finite set `J`, and
`-K ≤ G u`, then `G` is interval integrable on `[p, q]`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology

/-- A continuous function on `[p, q]` with nonnegative derivative off a finite set is monotone. -/
lemma cp_mono_aux (J : Finset ℝ) : ∀ (p q : ℝ) (f : ℝ → ℝ), p ≤ q →
    ContinuousOn f (Icc p q) → (∀ u ∈ Ioo p q, u ∉ J → ∃ d, HasDerivAt f d u ∧ 0 ≤ d) →
    MonotoneOn f (Icc p q) := by
  induction J using Finset.induction_on with
  | empty =>
    intro p q f hpq hf h
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q) hf ?_ ?_
    · rw [interior_Icc]
      intro u hu
      obtain ⟨d, hd, -⟩ := h u hu (Finset.notMem_empty u)
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨d, hd, hd0⟩ := h u hu (Finset.notMem_empty u)
      rw [hd.deriv]
      exact hd0
  | @insert a J ha ih =>
    intro p q f hpq hf h
    by_cases hap : a ∈ Ioo p q
    · have h1 : MonotoneOn f (Icc p a) := by
        refine ih p a f hap.1.le (hf.mono (Icc_subset_Icc le_rfl hap.2.le)) ?_
        intro u hu huJ
        exact h u ⟨hu.1, lt_of_lt_of_le hu.2 hap.2.le⟩
          (fun hm => (Finset.mem_insert.1 hm).elim (fun e => hu.2.ne e) huJ)
      have h2 : MonotoneOn f (Icc a q) := by
        refine ih a q f hap.2.le (hf.mono (Icc_subset_Icc hap.1.le le_rfl)) ?_
        intro u hu huJ
        exact h u ⟨lt_trans hap.1 hu.1, hu.2⟩
          (fun hm => (Finset.mem_insert.1 hm).elim (fun e => hu.1.ne' e) huJ)
      intro x hx y hy hxy
      by_cases hxa : x ≤ a
      · by_cases hay : a ≤ y
        · exact (h1 ⟨hx.1, hxa⟩ ⟨hap.1.le, le_rfl⟩ hxa).trans
            (h2 ⟨le_rfl, hap.2.le⟩ ⟨hay, hy.2⟩ hay)
        · exact h1 ⟨hx.1, hxa⟩ ⟨hy.1, (not_le.1 hay).le⟩ hxy
      · exact h2 ⟨(not_le.1 hxa).le, hx.2⟩ ⟨(not_le.1 hxa).le.trans hxy, hy.2⟩ hxy
    · refine ih p q f hpq hf ?_
      intro u hu huJ
      refine h u hu (fun hm => (Finset.mem_insert.1 hm).elim (fun e => hap ?_) huJ)
      rw [← e]
      exact hu

/-- **L1**: integrability of a derivative bounded below, off a finite set. -/
theorem cp_L1 {F G : ℝ → ℝ} {p q K : ℝ} {J : Finset ℝ} (hpq : p ≤ q)
    (hF : ContinuousOn F (Icc p q))
    (hG : ∀ u ∈ Ioo p q, u ∉ J → HasDerivAt F (G u) u ∧ -K ≤ G u) :
    IntervalIntegrable G volume p q := by
  set Φ : ℝ → ℝ := fun u => F u + K * u with hΦ
  have hΦc : ContinuousOn Φ (Icc p q) :=
    hF.add (by fun_prop : Continuous fun u : ℝ => K * u).continuousOn
  have hΦd : ∀ u ∈ Ioo p q, u ∉ J → HasDerivAt Φ (G u + K) u := by
    intro u hu huJ
    have h : HasDerivAt (fun y => F y + K * y) (G u + K * 1) u :=
      (hG u hu huJ).1.add ((hasDerivAt_id' u).const_mul K)
    rw [mul_one] at h
    exact h
  have hmono : MonotoneOn Φ (Icc p q) := by
    refine cp_mono_aux J p q Φ hpq hΦc ?_
    intro u hu huJ
    exact ⟨G u + K, hΦd u hu huJ, by linarith [(hG u hu huJ).2]⟩
  have hdΦ : IntervalIntegrable (deriv Φ) volume p q := by
    have hm : MonotoneOn Φ (uIcc p q) := by rwa [uIcc_of_le hpq]
    exact hm.intervalIntegrable_deriv
  have hfin : ({p, q} ∪ (J : Set ℝ)).Finite := (Set.toFinite _).union J.finite_toSet
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({p, q} ∪ (J : Set ℝ)) :=
    measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)
  have hae : ∀ᵐ u ∂(volume.restrict (Ioc p q)), G u = deriv Φ u - K := by
    filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem measurableSet_Ioc] with u hu1 hu2
    have hu_oo : u ∈ Ioo p q :=
      ⟨hu2.1, lt_of_le_of_ne hu2.2 (fun e => hu1 (Or.inl (Or.inr e)))⟩
    have hu_nJ : u ∉ J := fun hm => hu1 (Or.inr hm)
    rw [(hΦd u hu_oo hu_nJ).deriv]
    ring
  have hdΦ' : IntervalIntegrable (fun u => deriv Φ u - K) volume p q :=
    hdΦ.sub intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq] at hdΦ' ⊢
  exact hdΦ'.congr_fun_ae (hae.mono fun u hu => hu.symm)

/-- **L2**: uniform lower bound of the slab derivative along a trajectory, at a time `u` in the
open slab. The constants `C4` (from `cp_t4'`) and `Cg` (from `cp_g_deriv`) are absolute. -/
theorem cp_slabD_lower : ∃ C4 Cg : ℝ, ∀ (ε U s w Vb Λ R L A : ℝ) (m : ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v acc : Pos),
    cp_Slabs ε U w {m} σ σ' a → 0 ≤ Vb → 1 ≤ Λ → 1 + Real.log (2 + 4 * R / ε) ≤ Λ →
    L ^ 2 * w ≤ U / 16 → ‖x‖ ≤ R → u ∈ Ioo (σ m) (σ' m) →
    (∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u) →
    (∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e u) u) →
    (∀ e ∈ 𝒞 m, ‖Vd m e u‖ ≤ Vb) →
    (∀ e ∈ 𝒞 m, 16 * Λ * ‖Xd m e u - V m e u‖ ≤ U / 8) →
    (∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖) →
    (∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) → ‖acc‖ ≤ A →
    -(s ^ 2 * (C4 * (Vb * Λ / U ^ 2)
          + (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * C4 * Real.exp (-L ^ 2 / 4))
        + Cg * s ^ 2 * Real.log (2 + 2 * R / ε) * (U⁻¹ * (w ^ 1)⁻¹) * A)
      ≤ cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u x v acc := by
  obtain ⟨C4, -, hC4⟩ := cp_t4'
  obtain ⟨Cg, hCg⟩ := cp_g_deriv
  refine ⟨C4, Cg, fun ε U s w Vb Λ R L A m σ σ' a 𝒞 X V Xd Vd u x v acc hS hVb hΛ1 hΛ hL hx hu
    hX hV hVd hdev hsel hXR hacc => ?_⟩
  obtain ⟨hε, -, -, -⟩ := hS.pos
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
  have hu' : u ∈ Ico (σ m) (σ' m) := Ioo_subset_Ico_self hu
  have hXR' : ∀ m' ∈ ({m} : Finset ℕ), ∀ e ∈ 𝒞 m', ‖X m' e u‖ ≤ R := by
    intro m' hm' e he
    rw [Finset.mem_singleton] at hm'
    subst hm'
    exact hXR e he
  have hΛ2 : 1 + Real.log (1 + 2 * R / ε) ≤ Λ := by
    have h1 : Real.log (1 + 2 * R / ε) ≤ Real.log (2 + 4 * R / ε) := by
      apply Real.log_le_log (by positivity)
      have e4 : 4 * R / ε = 2 * (2 * R / ε) := by ring
      have : 0 ≤ 2 * R / ε := by positivity
      rw [e4]; linarith
    linarith
  have hTr := (hC4 ε U w s Vb Λ (2 * R) L {m} σ σ' a 𝒞 X V (fun k e => Xd k e u)
    (fun k e => Vd k e u) u x v hS hVb hΛ1 hΛ2 hL
    (by intro m' hm'; rw [Finset.mem_singleton] at hm'; subst hm'
        exact ⟨hu.1.ne', hu.2.ne⟩)
    (by intro m' hm' e he
        rw [Finset.mem_singleton] at hm'; subst hm'; exact hX e he)
    (by intro m' hm' e he
        rw [Finset.mem_singleton] at hm'; subst hm'; exact hV e he)
    (by intro m' hm' e he
        rw [Finset.mem_singleton] at hm'; subst hm'
        exact (norm_sub_le _ _).trans (by linarith [hXR e he]))
    (by intro m' hm' e he
        rw [Finset.mem_singleton] at hm'; subst hm'; exact hVd e he)
    (by intro m' hm' e he
        rw [Finset.mem_singleton] at hm'; subst hm'; exact hdev e he)
    (by intro m' hm' e he
        rw [Finset.mem_singleton] at hm'; subst hm'; exact hsel e he)).2
  have hQ := cp_Qp_nonneg_bal ε s w {m} σ σ' a 𝒞 X u x v hε
  have hfun : (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x y)
      = (fun y => cp_g ε U s w {m} σ σ' a 𝒞 X V u x y) :=
    funext fun y => (cp_g_single m σ σ' a 𝒞 X V u x y hu').symm
  have hG : ‖fderiv ℝ (fun y => cp_g ε U s w {m} σ σ' a 𝒞 X V u x y) v‖
      ≤ Cg * s ^ 2 * Real.log (2 + 2 * R / ε) * (U⁻¹ * (w ^ 1)⁻¹) := by
    have h := hCg ε U w s {m} σ σ' a 𝒞 X V hS u R x v 1 (by norm_num) hx hXR'
    rw [norm_iteratedFDeriv_one] at h
    exact h
  have hvel : ‖fderiv ℝ (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x y) v acc‖
      ≤ Cg * s ^ 2 * Real.log (2 + 2 * R / ε) * (U⁻¹ * (w ^ 1)⁻¹) * A := by
    rw [hfun]
    calc ‖fderiv ℝ (fun y => cp_g ε U s w {m} σ σ' a 𝒞 X V u x y) v acc‖
        ≤ ‖fderiv ℝ (fun y => cp_g ε U s w {m} σ σ' a 𝒞 X V u x y) v‖ * ‖acc‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul hG hacc (norm_nonneg _) ((norm_nonneg _).trans hG)
  unfold cp_slabD
  have hvel' := hvel
  rw [Real.norm_eq_abs] at hvel'
  have hab := abs_le.1 hvel'
  linarith [hab.1, hTr, hQ]

end ChaosF.Proofs
