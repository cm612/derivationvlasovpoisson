module

public import RieszChaos.ProofsB.StrongProfile.SFStatements
public import RieszChaos.ProofsB.StrongProfile.SFKernel

/-!
# Short-time bounds for the characteristics and the transported Gaussian

For a field `E` which is jointly continuous, bounded by `M` and uniformly
`L`-Lipschitz in the spatial variable, we bound the displacement of the
characteristics of `(v, E_t(x))` on a short time interval `[0, τ]`, and
deduce Gaussian decay of the transported density `f_t = spDatum ∘ Φ_{0,t}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

lemma norm_sq_le_phaseNormSq (z : Phase) : ‖z‖ ^ 2 ≤ phaseNormSq z := by
  have hm : ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z
  rw [hm]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h, phaseNormSq_def]
    nlinarith [sq_nonneg ‖z.1‖]
  · rw [max_eq_left h, phaseNormSq_def]
    nlinarith [sq_nonneg ‖z.2‖]

lemma phaseNormSq_le_two_norm_sq (z : Phase) : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := by
  rw [Prod.norm_def, phaseNormSq_def]
  set a := ‖z.1‖
  set b := ‖z.2‖
  have ha : a ≤ max a b := le_max_left _ _
  have hb : b ≤ max a b := le_max_right _ _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hm0 : 0 ≤ max a b := le_trans ha0 ha
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (max a b), mul_nonneg ha0 hb0,
    sq_nonneg (a - b)]

/-- The Vlasov field of an `L`-Lipschitz spatial field is `max 1 L`-Lipschitz
for the product norm on phase space. -/
lemma spVF_lipschitzWith {E : ℝ → Pos → Pos} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖) (t : ℝ) :
    LipschitzWith (Real.toNNReal (max 1 L)) (spVF E t) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 L))]
  have hz : ‖z - z'‖ = max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := Prod.norm_def (z - z')
  have h1 : ‖z.2 - z'.2‖ ≤ (max 1 L) * ‖z - z'‖ := by
    rw [hz]
    exact (le_max_right _ _).trans (le_mul_of_one_le_left
      (le_trans (norm_nonneg _) (le_max_left _ _)) (le_max_left _ _))
  have h2 : ‖E t z.1 - E t z'.1‖ ≤ (max 1 L) * ‖z - z'‖ := by
    have := hLip t z.1 z'.1
    have hx : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := by rw [hz]; exact le_max_left _ _
    calc ‖E t z.1 - E t z'.1‖ ≤ L * ‖z.1 - z'.1‖ := this
      _ ≤ L * ‖z - z'‖ := mul_le_mul_of_nonneg_left hx hL0
      _ ≤ (max 1 L) * ‖z - z'‖ := mul_le_mul_of_nonneg_right (le_max_right 1 L) (norm_nonneg _)
  have hpair : spVF E t z - spVF E t z' =
      ((z.2 - z'.2), (E t z.1 - E t z'.1)) := by
    simp [spVF]
  rw [hpair, Prod.norm_def]
  exact max_le h1 h2

lemma spVF_continuous_uncurry {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2)) :
    Continuous (Function.uncurry (spVF E)) := by
  have hmap : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have h1 : Continuous (fun p : ℝ × Phase => E p.1 p.2.1) := hEc.comp hmap
  have hfun : Function.uncurry (spVF E) =
      fun p : ℝ × Phase => (p.2.2, E p.1 p.2.1) := by
    funext p
    simp [Function.uncurry, spVF]
  rw [hfun]
  exact continuous_snd.snd.prodMk h1

/-- Velocity displacement of the forward characteristic `s ↦ φ s 0 w` under
a field bounded by `M`. -/
lemma sp_flow_forward_vel_bound {E : ℝ → Pos → Pos} {M : ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (w : Phase) :
    ‖(φ t 0 w).2 - w.2‖ ≤ M * t := by
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r : ℝ => (φ r 0 w).2) (E s (φ s 0 w).1) (Set.Icc 0 t) s := by
    intro s hs
    have hd : HasDerivAt (fun r : ℝ => φ r 0 w) (spVF E s (φ s 0 w)) s := hφ.deriv 0 w s
    have hd2 : HasDerivAt (fun r : ℝ => (φ r 0 w).2) (E s (φ s 0 w).1) s := hd.snd
    exact hd2.hasDerivWithinAt
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖E s (φ s 0 w).1‖ ≤ M := fun s hs => hM s _
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => (φ r 0 w).2)
    (f' := fun s => E s (φ s 0 w).1) (s := Set.Icc (0:ℝ) t) (C := M)
    hder hbd (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simpa [hφ.self, Real.norm_eq_abs, abs_of_nonneg ht] using h

/-- Position displacement of the forward characteristic under a field bounded
by `M`. -/
lemma sp_flow_forward_pos_bound {E : ℝ → Pos → Pos} {M : ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (w : Phase) :
    ‖(φ t 0 w).1 - w.1‖ ≤ t * (‖w.2‖ + M * t) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hvel : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖(φ s 0 w).2‖ ≤ ‖w.2‖ + M * t := by
    intro s hs
    have h1 : ‖(φ s 0 w).2 - w.2‖ ≤ M * s :=
      sp_flow_forward_vel_bound hφ hM hs.1 w
    have h2 : M * s ≤ M * t := mul_le_mul_of_nonneg_left hs.2 hM0
    have htri : ‖(φ s 0 w).2‖ ≤ ‖(φ s 0 w).2 - w.2‖ + ‖w.2‖ := by
      have hEq : ‖(φ s 0 w).2‖ = ‖((φ s 0 w).2 - w.2) + w.2‖ := by
        congr 1
        abel
      rw [hEq]
      exact norm_add_le ((φ s 0 w).2 - w.2) w.2
    calc ‖(φ s 0 w).2‖ ≤ ‖(φ s 0 w).2 - w.2‖ + ‖w.2‖ := htri
      _ ≤ M * t + ‖w.2‖ := by linarith [h1.trans h2]
      _ = ‖w.2‖ + M * t := by ring
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r : ℝ => (φ r 0 w).1) (φ s 0 w).2 (Set.Icc 0 t) s := by
    intro s hs
    have hd : HasDerivAt (fun r : ℝ => φ r 0 w) (spVF E s (φ s 0 w)) s := hφ.deriv 0 w s
    have hd1 : HasDerivAt (fun r : ℝ => (φ r 0 w).1) (φ s 0 w).2 s := hd.fst
    exact hd1.hasDerivWithinAt
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖(φ s 0 w).2‖ ≤ ‖w.2‖ + M * t := hvel
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => (φ r 0 w).1)
    (f' := fun s => (φ s 0 w).2) (s := Set.Icc (0:ℝ) t) (C := ‖w.2‖ + M * t)
    hder hbd (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simpa [hφ.self, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm] using h

/-- Group inverse of a two-parameter flow of a Lipschitz field. -/
lemma sp_flow_inv {E : ℝ → Pos → Pos} {L : ℝ} (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (t s : ℝ) (z : Phase) : φ t s (φ s t z) = z := by
  have hFc := spVF_continuous_uncurry hEc
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  have h := CoulombCutoff.timedepFlow_comp hFc hF_lip hφ t s t z
  rw [hφ.self] at h
  exact h.symm

/-- Backward velocity displacement: `‖(Φ_{0,t} z)_v - z_v‖ ≤ M t` for `t ≥ 0`. -/
lemma sp_flow_backward_vel_bound {E : ℝ → Pos → Pos} {M L : ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (z : Phase) :
    ‖(φ 0 t z).2 - z.2‖ ≤ M * t := by
  have hinv := sp_flow_inv hL0 hEc hLip hφ t 0 z
  have h := sp_flow_forward_vel_bound hφ hM ht (φ 0 t z)
  rw [hinv] at h
  simpa [norm_sub_rev] using h

/-- Backward position displacement: `‖(Φ_{0,t} z)_x - z_x‖ ≤ t (|z_v| + 2 M t)`. -/
lemma sp_flow_backward_pos_bound {E : ℝ → Pos → Pos} {M L : ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (z : Phase) :
    ‖(φ 0 t z).1 - z.1‖ ≤ t * (‖z.2‖ + 2 * M * t) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hinv := sp_flow_inv hL0 hEc hLip hφ t 0 z
  have h := sp_flow_forward_pos_bound hφ hM ht (φ 0 t z)
  rw [hinv] at h
  have hvel := sp_flow_backward_vel_bound hL0 hEc hLip hφ hM ht z
  have hw : ‖(φ 0 t z).2‖ ≤ ‖z.2‖ + M * t := by
    calc ‖(φ 0 t z).2‖ ≤ ‖(φ 0 t z).2 - z.2‖ + ‖z.2‖ := by
          have hEq : ‖(φ 0 t z).2‖ = ‖((φ 0 t z).2 - z.2) + z.2‖ := by
            congr 1; abel
          rw [hEq]; exact norm_add_le _ _
      _ ≤ M * t + ‖z.2‖ := by linarith
      _ = ‖z.2‖ + M * t := by ring
  have h1 : ‖(φ 0 t z).1 - z.1‖ = ‖z.1 - (φ 0 t z).1‖ := norm_sub_rev _ _
  rw [h1]
  calc ‖z.1 - (φ 0 t z).1‖ ≤ t * (‖(φ 0 t z).2‖ + M * t) := h
    _ ≤ t * ((‖z.2‖ + M * t) + M * t) := by gcongr
    _ = t * (‖z.2‖ + 2 * M * t) := by ring

/-- Product-norm displacement of the backward characteristic. -/
lemma sp_flow_backward_displacement {E : ℝ → Pos → Pos} {M L : ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (z : Phase) :
    ‖φ 0 t z - z‖ ≤ t * ‖z‖ + 2 * M * t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hvel := sp_flow_backward_vel_bound hL0 hEc hLip hφ hM ht z
  have hpos := sp_flow_backward_pos_bound hL0 hEc hLip hφ hM ht z
  have hpair : φ 0 t z - z = ((φ 0 t z).1 - z.1, (φ 0 t z).2 - z.2) := rfl
  rw [hpair, Prod.norm_def]
  refine max_le ?_ ?_
  · have hz2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    calc ‖(φ 0 t z).1 - z.1‖ ≤ t * (‖z.2‖ + 2 * M * t) := hpos
      _ ≤ t * (‖z‖ + 2 * M * 1) := by
          gcongr
      _ = t * ‖z‖ + 2 * M * t := by ring
  · have h1 : M * t ≤ 2 * M * t := by nlinarith [hM0, ht]
    calc ‖(φ 0 t z).2 - z.2‖ ≤ M * t := hvel
      _ ≤ 2 * M * t := h1
      _ ≤ t * ‖z‖ + 2 * M * t := by nlinarith [mul_nonneg ht (norm_nonneg z)]

/-- Gaussian decay of the transported Gaussian `spRaw ∘ Φ_{0,t}` on a short
time interval. -/
lemma sp_transport_spRaw_bound {E : ℝ → Pos → Pos} {M L τ : ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (z : Phase) :
    spRaw (φ 0 t z) ≤ Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have ht1 : t ≤ 1 := le_trans htτ (le_trans hτ1 (by norm_num))
  have hdisp := sp_flow_backward_displacement hL0 hEc hLip hφ hM ht0 ht1 z
  have hdisp' : ‖φ 0 t z - z‖ ≤ (1 / 4) * ‖z‖ + 1 / 16 := by
    have h1 : t * ‖z‖ ≤ (1 / 4) * ‖z‖ := by
      gcongr
      exact le_trans htτ hτ1
    have h2 : 2 * M * t ≤ 1 / 16 := by
      have : M * t ≤ M * τ := mul_le_mul_of_nonneg_left htτ hM0
      nlinarith [this, hMτ]
    linarith
  by_cases hz : 1 ≤ ‖z‖
  · have hzpos : 0 < ‖z‖ := by linarith
    have hlt : ‖φ 0 t z - z‖ ≤ (1 / 2) * ‖z‖ := by
      have hh : 1 / 16 ≤ (1 / 4) * ‖z‖ := by nlinarith [hz]
      linarith
    have hnorm_ge : (1 / 2) * ‖z‖ ≤ ‖φ 0 t z‖ := by
      have htri : ‖z‖ ≤ ‖φ 0 t z‖ + ‖φ 0 t z - z‖ := by
        have h := norm_add_le (z - φ 0 t z) (φ 0 t z)
        have e : (z - φ 0 t z) + φ 0 t z = z := by abel
        rw [e] at h
        rw [norm_sub_rev] at h
        linarith
      linarith
    have hsq_le : ‖φ 0 t z‖ ^ 2 ≤ phaseNormSq (φ 0 t z) := norm_sq_le_phaseNormSq _
    have hsq_z : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := phaseNormSq_le_two_norm_sq z
    have hQ : (1 / 8) * phaseNormSq z ≤ phaseNormSq (φ 0 t z) := by
      have hnn : 0 ≤ (1 / 2) * ‖z‖ := by positivity
      have h1 : (1 / 2 * ‖z‖) ^ 2 ≤ ‖φ 0 t z‖ ^ 2 := pow_le_pow_left₀ hnn hnorm_ge 2
      have h2 : ‖z‖ ^ 2 ≤ 4 * ‖φ 0 t z‖ ^ 2 := by nlinarith [h1]
      nlinarith [hsq_z, hsq_le]
    have hexp : spRaw (φ 0 t z) ≤ Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by
      have hEq : spRaw (φ 0 t z) = Real.exp (-(phaseNormSq (φ 0 t z))) := rfl
      rw [hEq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hC : (1 : ℝ) ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
    nlinarith [Real.exp_pos (-(1 / 8 : ℝ) * phaseNormSq z), hexp, hC]
  · have hzlt : ‖z‖ < 1 := lt_of_not_ge hz
    have hQle : phaseNormSq z ≤ 2 := by
      have := phaseNormSq_le_two_norm_sq z
      nlinarith [sq_nonneg ‖z‖, hzlt, norm_nonneg z]
    have hsp : spRaw (φ 0 t z) ≤ 1 := by
      have hEq : spRaw (φ 0 t z) = Real.exp (-(phaseNormSq (φ 0 t z))) := rfl
      rw [hEq]
      exact Real.exp_le_one_iff.mpr (by nlinarith [phaseNormSq_nonneg (φ 0 t z)])
    have hE : (1 : ℝ) ≤ Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by
      have h1 : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : (1 : ℝ) = Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) := by
        rw [← Real.exp_add]; norm_num
      calc (1 : ℝ) = Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) := h2
        _ ≤ Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    exact hsp.trans hE

/-- Gaussian decay of the spatial density `ρ_t(y) = ∫ f_t(y,v) dv` of the
transported Gaussian. -/
lemma sp_transport_density_bound {E : ℝ → Pos → Pos} {M L τ : ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (y : Pos) :
    ‖spatialDensity (fun s z => spDatum (φ 0 s z)) t y‖ ≤
      (((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) * (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ)) *
        Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
  let C : ℝ := (Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)
  have hC0 : 0 ≤ C := by
    have hpi : 0 < Real.pi ^ (3 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos 3
    positivity
  let Ey : ℝ := Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)
  have hEy0 : 0 ≤ Ey := (Real.exp_pos _).le
  have hpt : ∀ v : Pos, ‖spDatum (φ 0 t (y, v))‖ ≤
      C * Ey * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
    intro v
    have hraw := sp_transport_spRaw_bound hL0 hEc hLip hφ hM hτ1 hMτ ht0 htτ (y, v)
    have hQ : phaseNormSq ((y, v) : Phase) = ‖y‖ ^ 2 + ‖v‖ ^ 2 := rfl
    have hsp : spDatum (φ 0 t (y, v)) = ((Real.pi ^ (3 : ℝ))⁻¹) * spRaw (φ 0 t (y, v)) := rfl
    rw [hsp, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (inv_nonneg.mpr (Real.rpow_pos_of_pos Real.pi_pos 3).le) (spRaw_pos _).le)]
    calc ((Real.pi ^ (3 : ℝ))⁻¹) * spRaw (φ 0 t (y, v))
        ≤ ((Real.pi ^ (3 : ℝ))⁻¹) * (Real.exp (1 / 4) *
            Real.exp (-(1 / 8 : ℝ) * phaseNormSq ((y, v) : Phase))) := by
          gcongr
      _ = C * Ey * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
          rw [hQ]
          have hsplit : Real.exp (-(1 / 8 : ℝ) * (‖y‖ ^ 2 + ‖v‖ ^ 2)) =
              Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsplit]
          simp only [C, Ey]
          ring
  have hint_ub : ‖spatialDensity (fun s z => spDatum (φ 0 s z)) t y‖ ≤
      ∫ v : Pos, C * Ey * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
    unfold spatialDensity
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
      ((spGaussIntegrable (1 / 8) (by norm_num)).const_mul (C * Ey)) ?_
    filter_upwards with v
    exact hpt v
  calc ‖spatialDensity (fun s z => spDatum (φ 0 s z)) t y‖
      ≤ ∫ v : Pos, C * Ey * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := hint_ub
    _ = C * Ey * (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [integral_const_mul, spGaussIntegral (1 / 8) (by norm_num)]
    _ = (((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) * (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ)) *
          Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
        simp only [C, Ey]
        ring

end RieszChaos.I1
