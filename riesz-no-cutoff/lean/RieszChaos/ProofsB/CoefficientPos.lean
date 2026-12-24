module

public import RieszChaos.ProofsB.SoftBetaContinuity

/-!
# Positivity of the Landau coefficient `I_s`

This module proves `0 < landauCoefficientAux f s` under `SoftProfileCoulomb T0 f`
and `s ∈ softTimeInterval T0`, using only `RieszChaos.Soft.Setup`,
`RieszChaos.ProofsB.SoftPositivity` and the mirrored coefficient definitions of
`RieszChaos.ProofsB.SoftBetaContinuity` (no statement file is imported).
-/

@[expose] public section


namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

private lemma coeff_eq_zero_of_linearIndependent {v w : Pos}
    (hli : LinearIndependent ℝ ![v, w]) {a b : ℝ}
    (h : a • v + b • w = 0) : a = 0 ∧ b = 0 :=
  (LinearIndependent.pair_iff.mp hli) a b h

private lemma indep_single01 :
    LinearIndependent ℝ ![(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Pos),
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : Pos)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun x : Pos => (x : Fin 3 → ℝ) (0 : Fin 3)) h
  have h1 := congrArg (fun x : Pos => (x : Fin 3 → ℝ) (1 : Fin 3)) h
  simp [EuclideanSpace.single] at h0 h1
  exact ⟨h0, h1⟩

private lemma single0_ne_zero :
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Pos) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Pos => (x : Fin 3 → ℝ) (0 : Fin 3)) h
  simp [EuclideanSpace.single] at h0

private lemma exists_indep_of_ne_zero {v : Pos} (hv : v ≠ 0) :
    ∃ z : Pos, LinearIndependent ℝ ![v, z] := by
  by_contra h
  push Not at h
  let e0 : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : Pos := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have h0 : ¬ LinearIndependent ℝ ![v, e0] := h e0
  have h1 : ¬ LinearIndependent ℝ ![v, e1] := h e1
  have hpar0 : ∃ a : ℝ, a • v = e0 := by
    by_contra H
    push Not at H
    exact h0 ((LinearIndependent.pair_iff' (K := ℝ) (V := Pos) hv).mpr H)
  have hpar1 : ∃ b : ℝ, b • v = e1 := by
    by_contra H
    push Not at H
    exact h1 ((LinearIndependent.pair_iff' (K := ℝ) (V := Pos) hv).mpr H)
  obtain ⟨a, ha⟩ := hpar0
  obtain ⟨b, hb⟩ := hpar1
  have hlin := coeff_eq_zero_of_linearIndependent indep_single01
    (a := b) (b := -a) (by
      calc
        b • e0 + (-a) • e1 = b • (a • v) + (-a) • (b • v) := by rw [ha, hb]
        _ = (b * a) • v + ((-a) * b) • v := by rw [smul_smul, smul_smul]
        _ = (b * a + (-a) * b) • v := by rw [add_smul]
        _ = 0 := by ring_nf; simp)
  have hb0 : b = 0 := hlin.1
  have ha0 : a = 0 := by linarith [hlin.2]
  subst hb0
  subst ha0
  simp [e0] at ha
  exact single0_ne_zero (by simpa [e0] using ha.symm)

private lemma indep_swap_of_dependent {w v z : Pos} (hv : v ≠ 0) (hw : w ≠ 0)
    (hdep : ¬ LinearIndependent ℝ ![w, v])
    (hzv : LinearIndependent ℝ ![v, z]) :
    LinearIndependent ℝ ![w, z] := by
  by_contra hnot
  have hparw : ∃ a : ℝ, a • w = v := by
    by_contra H
    push Not at H
    exact hdep ((LinearIndependent.pair_iff' (K := ℝ) (V := Pos) hw).mpr H)
  have hparz : ∃ b : ℝ, b • w = z := by
    by_contra H
    push Not at H
    exact hnot ((LinearIndependent.pair_iff' (K := ℝ) (V := Pos) hw).mpr H)
  obtain ⟨a, ha⟩ := hparw
  obtain ⟨b, hb⟩ := hparz
  have ha0 : a ≠ 0 := by
    intro ha0
    subst ha0
    simp at ha
    exact hv ha.symm
  have hzv' := (LinearIndependent.pair_iff' (K := ℝ) (V := Pos) hv).mp hzv
  apply hzv' (b * a⁻¹)
  -- z = b • w = b • (a⁻¹ • v)
  have hw : w = a⁻¹ • v := by
    rw [← ha, inv_smul_smul₀ ha0]
  rw [hw] at hb
  rw [← hb, smul_smul]

/-- If every difference `g v - g w` is parallel to `v - w`, then `g` is affine. -/
lemma affine_of_parallel_differences (g : Pos → Pos)
    (hpar : ∀ v w : Pos, ∃ c : ℝ, g v - g w = c • (v - w)) :
    ∃ b : Pos, ∃ c : ℝ, ∀ v : Pos, g v = b + c • v := by
  classical
  have hpar0 : ∀ v : Pos, ∃ c : ℝ, g v - g 0 = c • v := by
    intro v
    obtain ⟨c, hc⟩ := hpar v 0
    refine ⟨c, ?_⟩
    simpa using hc
  let lam : Pos → ℝ := fun v => Classical.choose (hpar0 v)
  have hlam : ∀ v : Pos, g v - g 0 = lam v • v := by
    intro v
    exact Classical.choose_spec (hpar0 v)
  -- independent vectors have equal lambda
  have hkey : ∀ v w : Pos, LinearIndependent ℝ ![v, w] → lam v = lam w := by
    intro v w hli
    have hcoef : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 :=
      fun a b h => coeff_eq_zero_of_linearIndependent hli h
    have hvw : v + w ≠ 0 := by
      intro hsum
      have h01 := hcoef 1 1 (by simpa [one_smul] using hsum)
      norm_num at h01
    obtain ⟨c1, hc1⟩ := hpar (v + w) v
    obtain ⟨c2, hc2⟩ := hpar (v + w) w
    have hc1' : g (v + w) - g v = c1 • w := by simpa using hc1
    have hc2' : g (v + w) - g w = c2 • v := by simpa using hc2
    have hsum1 : g (v + w) = g 0 + lam (v + w) • (v + w) := by
      rw [← hlam (v + w)]; abel
    have hsumv : g v = g 0 + lam v • v := by rw [← hlam v]; abel
    have hsumw : g w = g 0 + lam w • w := by rw [← hlam w]; abel
    have hA : (lam (v + w) - lam v) • v + (lam (v + w) - c1) • w = 0 := by
      have h := hc1'
      rw [hsum1, hsumv] at h
      calc
        (lam (v + w) - lam v) • v + (lam (v + w) - c1) • w
            = (lam (v + w) • (v + w) - lam v • v) - c1 • w := by
                simp [sub_smul, smul_add]
                abel
        _ = (g 0 + lam (v + w) • (v + w) - (g 0 + lam v • v)) - c1 • w := by
                simp
        _ = (g (v + w) - g v) - c1 • w := by rw [hsum1, hsumv]
        _ = 0 := by rw [hc1']; abel
    have hB : (lam (v + w) - c2) • v + (lam (v + w) - lam w) • w = 0 := by
      have h := hc2'
      rw [hsum1, hsumw] at h
      calc
        (lam (v + w) - c2) • v + (lam (v + w) - lam w) • w
            = (lam (v + w) • (v + w) - lam w • w) - c2 • v := by
                simp [sub_smul, smul_add]
                abel
        _ = (g 0 + lam (v + w) • (v + w) - (g 0 + lam w • w)) - c2 • v := by
                simp
        _ = (g (v + w) - g w) - c2 • v := by rw [hsum1, hsumw]
        _ = 0 := by rw [hc2']; abel
    have hAv : lam (v + w) = lam v := by
      have := (hcoef _ _ hA).1
      linarith
    have hBw : lam (v + w) = lam w := by
      have := (hcoef _ _ hB).2
      linarith
    linarith
  -- lambda is constant on all nonzero vectors
  have hconst : ∀ v w : Pos, v ≠ 0 → w ≠ 0 → lam v = lam w := by
    intro v w hv hw
    by_cases hli : LinearIndependent ℝ ![v, w]
    · exact hkey v w hli
    · obtain ⟨z, hzv⟩ := exists_indep_of_ne_zero hv
      have hzw : LinearIndependent ℝ ![w, z] :=
        indep_swap_of_dependent hv hw (by rwa [← LinearIndependent.pair_symm_iff]) hzv
      have h1 := hkey v z hzv
      have h2 := hkey w z hzw
      linarith
  let e0 : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0 : e0 ≠ 0 := single0_ne_zero
  refine ⟨g 0, lam e0, ?_⟩
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  · have hc : lam v = lam e0 := hconst v e0 hv he0
    have h := hlam v
    rw [hc] at h
    calc
      g v = g v - g 0 + g 0 := by abel
      _ = lam e0 • v + g 0 := by rw [h]
      _ = g 0 + lam e0 • v := by rw [add_comm]

end

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma norm_softPerpProjectionAux_apply_le (w x : Pos) :
    ‖softPerpProjectionAux w x‖ ≤ ‖x‖ := by
  by_cases hw : w = 0
  · subst hw
    simp [softPerpProjectionAux]
  · have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    rw [softPerpProjectionAux_apply]
    set b : ℝ := ⟪w, x⟫_ℝ with hb
    set n2 : ℝ := ‖w‖ ^ 2 with hn2
    have hn2pos : 0 < n2 := hw2
    have hinner : ⟪x, w⟫_ℝ = b := by rw [real_inner_comm]
    have hnorm2 : ‖x - (n2⁻¹ * b) • w‖ ^ 2 = ‖x‖ ^ 2 - b ^ 2 / n2 := by
      rw [norm_sub_sq_real, inner_smul_right, hinner]
      rw [show ‖(n2⁻¹ * b) • w‖ ^ 2 = (n2⁻¹ * b) ^ 2 * ‖w‖ ^ 2 by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
      rw [← hn2]
      field_simp [hn2pos.ne']
      ring
    have hle2 : ‖x - (n2⁻¹ * b) • w‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hnorm2]
      have hb2 : 0 ≤ b ^ 2 / n2 := by positivity
      linarith
    nlinarith [norm_nonneg (x - (n2⁻¹ * b) • w), norm_nonneg x]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma exists_smul_of_softPerpProjectionAux_eq_zero {w x : Pos}
    (h : softPerpProjectionAux w x = 0) : ∃ c : ℝ, x = c • w := by
  by_cases hw : w = 0
  · subst hw
    simp [softPerpProjectionAux] at h
    exact ⟨0, by simp [h]⟩
  · rw [softPerpProjectionAux_apply] at h
    exact ⟨(‖w‖ ^ 2)⁻¹ * ⟪w, x⟫_ℝ, (sub_eq_zero.mp h)⟩

lemma inner_eq_zero_of_parallel {v x : Pos} (h : ∃ c : ℝ, x = c • v) {k : Pos}
    (hk : ⟪v, k⟫_ℝ = 0) : ⟪x, k⟫_ℝ = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [real_inner_smul_left, hk, mul_zero]

lemma exists_smul_of_forall_inner_eq_zero {h w : Pos}
    (horth : ∀ k : Pos, ⟪h, k⟫_ℝ = 0 → ⟪w, k⟫_ℝ = 0) :
    ∃ c : ℝ, w = c • h := by
  by_cases hh : h = 0
  · subst hh
    have hwzero : ⟪w, w⟫_ℝ = 0 := horth w (by simp)
    have hw : w = 0 := inner_self_eq_zero.mp hwzero
    exact ⟨0, by simp [hw]⟩
  · have hh2 : ⟪h, h⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hh)
    let c : ℝ := ⟪h, w⟫_ℝ / ⟪h, h⟫_ℝ
    refine ⟨c, ?_⟩
    have hk : w - c • h = 0 := by
      have hkorth : ⟪h, w - c • h⟫_ℝ = 0 := by
        rw [inner_sub_right, inner_smul_right]
        dsimp [c]
        rw [div_mul_cancel₀ _ hh2, sub_self]
      have hwperp : ⟪w, w - c • h⟫_ℝ = 0 := horth (w - c • h) hkorth
      -- inner of w with k equals inner of k with itself
      have hkk : ⟪w - c • h, w - c • h⟫_ℝ = 0 := by
        calc
          ⟪w - c • h, w - c • h⟫_ℝ
              = ⟪w, w - c • h⟫_ℝ - c * ⟪h, w - c • h⟫_ℝ := by
                rw [inner_sub_left, real_inner_smul_left]
          _ = 0 := by rw [hwperp, hkorth, mul_zero, sub_zero]
      exact inner_self_eq_zero.mp hkk
    exact sub_eq_zero.mp hk

lemma gradient_eq_const_implies_log_affine {φ : Pos → ℝ} (hφ : Differentiable ℝ φ)
    {b : Pos} (hgrad : ∀ v : Pos, gradient φ v = b) :
    ∀ v : Pos, φ v = φ 0 + ⟪b, v⟫_ℝ := by
  let lin : Pos →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Pos b
  have hlin_apply : ∀ v : Pos, lin v = ⟪b, v⟫_ℝ := by
    intro v
    exact InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := b) (y := v)
  let ψ : Pos → ℝ := φ - (lin : Pos → ℝ)
  have hψdiff : Differentiable ℝ ψ :=
    hφ.sub (ContinuousLinearMap.differentiable lin)
  have hψderiv : ∀ v : Pos, fderiv ℝ ψ v = 0 := by
    intro v
    have hφfd : fderiv ℝ φ v = lin := by
      have h := (toDual_gradient (𝕜 := ℝ) (F := Pos) (f := φ) (x := v)).symm
      rw [hgrad v] at h
      exact h
    have hlin_fd : fderiv ℝ (fun v : Pos => lin v) v = lin :=
      (ContinuousLinearMap.hasFDerivAt lin (x := v)).fderiv
    change fderiv ℝ (φ - (lin : Pos → ℝ)) v = 0
    rw [fderiv_sub (hφ.differentiableAt) (ContinuousLinearMap.differentiable lin v)]
    rw [hφfd, hlin_fd, sub_self]
  intro v
  have hconst := is_const_of_fderiv_eq_zero hψdiff hψderiv v 0
  have hlin0 : lin 0 = 0 := map_zero lin
  have hv : φ v - lin v = φ 0 - lin 0 := hconst
  have hv' : φ v - ⟪b, v⟫_ℝ = φ 0 := by
    have : lin v = ⟪b, v⟫_ℝ := hlin_apply v
    rw [this] at hv
    rw [hlin0] at hv
    linarith
  linarith

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma scalar_eq_zero_of_norm_add_smul_le {b : Pos} {c C : ℝ}
    (hC : ∀ v : Pos, ‖b + c • v‖ ≤ C) : c = 0 := by
  by_contra hc
  let u : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hu : ‖u‖ = 1 := by
    simp [u, EuclideanSpace.single]
  have hcpos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + ‖b‖) / |c|)
  have hrpow : 0 ≤ (C + ‖b‖) / |c| := by
    have hC0 : 0 ≤ C := le_trans (norm_nonneg (b + c • (0 : Pos))) (hC 0)
    positivity
  have hnreal : 0 < (n : ℝ) := lt_of_le_of_lt hrpow hn
  have hnpos : 0 < n := by exact_mod_cast hnreal
  let v : Pos := (n : ℝ) • u
  have hvnorm : ‖v‖ = (n : ℝ) := by
    rw [show v = (n : ℝ) • u from rfl, norm_smul, hu]
    rw [Real.norm_eq_abs, abs_of_nonneg hnreal.le, mul_one]
  have hcvnorm : ‖c • v‖ = |c| * (n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, hvnorm]
  have hbnd := hC v
  have htri : ‖c • v‖ ≤ ‖b + c • v‖ + ‖b‖ := by
    have h := norm_sub_le (b + c • v) b
    simpa using h
  have hgt : C < |c| * (n : ℝ) - ‖b‖ := by
    have hmul : (C + ‖b‖) < |c| * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hn hcpos
      field_simp [hcpos.ne'] at this
      linarith
    linarith
  linarith

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma log_affine_contradicts_rapid_decay
    {f : ℝ → Phase → ℝ} {s : ℝ} {x0 : Pos} {b : Pos} {C : ℝ}
    (hexp : ∀ v : Pos, f s (x0, v) =
      Real.exp (Real.log (f s (x0, 0)) + ⟪b, v⟫_ℝ))
    (hdec : ∀ v : Pos,
      (1 + phaseNormSq ((x0, v) : Phase)) ^ (6 : ℕ) * f s (x0, v) ≤ C) :
    False := by
  let u : Pos := if b = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ) else b
  have hu_ne : u ≠ 0 := by
    by_cases hb : b = 0
    · simp [u, hb]
    · simp [u, hb] 
  have hk : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu_ne) 2
  have hbinner : 0 ≤ ⟪b, u⟫_ℝ := by
    by_cases hb : b = 0
    · simp [u, hb]
    · have hu_eq : u = b := by simp [u, hb]
      rw [hu_eq, real_inner_self_eq_norm_sq]
      positivity
  let E0 : ℝ := Real.exp (Real.log (f s (x0, 0)))
  have hE0 : 0 < E0 := Real.exp_pos _
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (E0 * ‖u‖ ^ 2))
  let t : ℝ := (N : ℝ) + 1
  have hNnonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht_gt : C / (E0 * ‖u‖ ^ 2) < t := by
    dsimp [t]
    linarith
  have hdenpos : 0 < E0 * ‖u‖ ^ 2 := mul_pos hE0 hk
  have hC_lt : C < E0 * (t ^ 2 * ‖u‖ ^ 2) := by
    have h1 : C < t * (E0 * ‖u‖ ^ 2) := (div_lt_iff₀ hdenpos).mp ht_gt
    have ht_sq : t ≤ t ^ 2 := by nlinarith [ht1]
    have hle : t * (E0 * ‖u‖ ^ 2) ≤ E0 * (t ^ 2 * ‖u‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right ht_sq hdenpos.le
      nlinarith
    linarith
  let v : Pos := t • u
  have hv_norm_sq : ‖v‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hdecv := hdec v
  have hphase_ge : 1 + ‖v‖ ^ 2 ≤ 1 + phaseNormSq ((x0, v) : Phase) := by
    dsimp [phaseNormSq]
    nlinarith [sq_nonneg ‖x0‖]
  have hpow_ge : 1 + ‖v‖ ^ 2 ≤ (1 + phaseNormSq ((x0, v) : Phase)) ^ (6 : ℕ) := by
    have hbase : (1 : ℝ) ≤ 1 + phaseNormSq ((x0, v) : Phase) := by
      have := phaseNormSq_nonneg ((x0, v) : Phase)
      linarith
    have h2 := pow_le_pow_right₀ hbase (by norm_num : (1 : ℕ) ≤ 6)
    have h2' : 1 + phaseNormSq ((x0, v) : Phase) ≤
        (1 + phaseNormSq ((x0, v) : Phase)) ^ (6 : ℕ) := by simpa using h2
    exact hphase_ge.trans h2'
  have hfge : E0 ≤ f s (x0, v) := by
    rw [hexp v]
    have hin : 0 ≤ ⟪b, v⟫_ℝ := by
      have hv_in : ⟪b, v⟫_ℝ = t * ⟪b, u⟫_ℝ := by
        dsimp [v]
        rw [real_inner_smul_right]
      rw [hv_in]
      positivity
    have harg : Real.log (f s (x0, 0)) ≤ Real.log (f s (x0, 0)) + ⟪b, v⟫_ℝ := by
      linarith
    have := Real.exp_le_exp.mpr harg
    simpa [E0] using this
  have hprod_ge : (1 + ‖v‖ ^ 2) * E0 ≤
      (1 + phaseNormSq ((x0, v) : Phase)) ^ (6 : ℕ) * f s (x0, v) := by
    exact mul_le_mul hpow_ge hfge hE0.le (by positivity)
  have hprod_le : (1 + ‖v‖ ^ 2) * E0 ≤ C := le_trans hprod_ge hdecv
  have hC_lt' : C < (1 + ‖v‖ ^ 2) * E0 := by
    rw [hv_norm_sq]
    have hEpos : 0 < E0 := hE0
    nlinarith
  linarith

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma exists_softPerpProjectionAux_velocityScore_ne_zero
    {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ∃ x v w : Pos, softPerpProjectionAux (v - w)
      (velocityScore f s (x, v) - velocityScore f s (x, w)) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  let x0 : Pos := 0
  let g : Pos → Pos := fun v => velocityScore f s (x0, v)
  have hpar : ∀ v w : Pos, ∃ c : ℝ, g v - g w = c • (v - w) := by
    intro v w
    exact exists_smul_of_softPerpProjectionAux_eq_zero (hzero x0 v w)
  obtain ⟨b, c, hg⟩ := affine_of_parallel_differences g hpar
  obtain ⟨B, hB0, hB⟩ := hf.score_boundedLipschitz.bounded
  have hbound : ∀ v : Pos, ‖b + c • v‖ ≤ B := by
    intro v
    rw [← hg v]
    exact hB s hs (x0, v)
  have hc0 : c = 0 := scalar_eq_zero_of_norm_add_smul_le hbound
  have hgconst : ∀ v : Pos, g v = b := by
    intro v
    rw [hg v, hc0, zero_smul, add_zero]
  have hfpos : ∀ z : Phase, 0 < f s z := fun z =>
    SoftProfileCoulomb.positive_at hf hs z
  let φ : Pos → ℝ := fun v => Real.log (f s (x0, v))
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (f s) := hf.regularity.slice_contDiff s hs
  have hslice_x : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => f s (x0, v)) :=
    hslice.comp (contDiff_prodMk_right x0)
  have hφcont : ContDiff ℝ (⊤ : ℕ∞) φ :=
    hslice_x.log (fun v => ne_of_gt (hfpos (x0, v)))
  have hφdiff : Differentiable ℝ φ := hφcont.differentiable (by simp)
  have hgrad : ∀ v : Pos, gradient φ v = b := by
    intro v
    have hsco := velocityScore_of_pos f s (x0, v) (hfpos (x0, v))
    have h1 : gradient φ v = g v := by simpa [φ, g] using hsco.symm
    rw [h1, hgconst v]
  have hphi := gradient_eq_const_implies_log_affine hφdiff hgrad
  have hexp : ∀ v : Pos, f s (x0, v) =
      Real.exp (Real.log (f s (x0, 0)) + ⟪b, v⟫_ℝ) := by
    intro v
    calc
      f s (x0, v) = Real.exp (Real.log (f s (x0, v))) :=
        (Real.exp_log (hfpos (x0, v))).symm
      _ = Real.exp (φ v) := rfl
      _ = Real.exp (φ 0 + ⟪b, v⟫_ℝ) := by rw [hphi v]
      _ = Real.exp (Real.log (f s (x0, 0)) + ⟪b, v⟫_ℝ) := rfl
  obtain ⟨C, hC0, hdecay⟩ := hf.regularity.rapid_decay 0 (by norm_num) 12
  have hdec : ∀ v : Pos,
      (1 + phaseNormSq ((x0, v) : Phase)) ^ (6 : ℕ) * f s (x0, v) ≤ C := by
    intro v
    have h := hdecay s hs ((x0, v) : Phase)
    rw [norm_iteratedFDeriv_zero] at h
    have hnorm : ‖f s ((x0, v) : Phase)‖ = f s (x0, v) := by
      rw [Real.norm_eq_abs, abs_of_pos (hfpos (x0, v))]
    rw [hnorm] at h
    have hbracket : japaneseBracket ((x0, v) : Phase) ^ (12 : ℕ) =
        (1 + phaseNormSq ((x0, v) : Phase)) ^ (6 : ℕ) := by
      calc
        japaneseBracket ((x0, v) : Phase) ^ (12 : ℕ) =
            (japaneseBracket ((x0, v) : Phase) ^ 2) ^ (6 : ℕ) := by ring
        _ = (1 + phaseNormSq ((x0, v) : Phase)) ^ (6 : ℕ) := by rw [japaneseBracket_sq]
    rwa [hbracket] at h
  exact log_affine_contradicts_rapid_decay (b := b) (C := C) hexp hdec

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma continuous_velocityScore_of_softBoundedLipschitz
    {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (h : SoftBoundedLipschitz T0 (velocityScore f)) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Continuous (velocityScore f s) := by
  obtain ⟨L, hL0, hL⟩ := h.lipschitz
  have hdist_le : ∀ z z' : Phase, phaseDist z z' ≤ 2 * dist z z' := by
    intro z z'
    have hprod : dist z z' = max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    rw [hprod]
    unfold phaseDist phaseNorm phaseNormSq
    set a := ‖z.1 - z'.1‖
    set b := ‖z.2 - z'.2‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hsq : a ^ 2 + b ^ 2 ≤ (2 * max a b) ^ 2 := by
      have haM : a ≤ max a b := le_max_left _ _
      have hbM : b ≤ max a b := le_max_right _ _
      have hMnon : 0 ≤ max a b := le_trans ha haM
      nlinarith [sq_nonneg (a - max a b), sq_nonneg (b - max a b)]
    have hsqrt : Real.sqrt (a ^ 2 + b ^ 2) ≤ 2 * max a b := by
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * max a b)] at h2
    exact hsqrt
  have hLip : LipschitzWith ⟨2 * (L + 1), by positivity⟩ (velocityScore f s) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro z z'
    rw [dist_eq_norm]
    have hscore := hL s hs z z'
    have h1 : phaseDist z z' ≤ 2 * dist z z' := hdist_le z z'
    have h2 : L * phaseDist z z' ≤ L * (2 * dist z z') :=
      mul_le_mul_of_nonneg_left h1 hL0
    have h3 : L * (2 * dist z z') ≤ (2 * (L + 1)) * dist z z' := by
      have hdist0 : 0 ≤ dist z z' := dist_nonneg
      nlinarith
    exact hscore.trans (h2.trans h3)
  exact hLip.continuous

lemma phaseDist_same_position (x v w : Pos) :
    phaseDist ((x, v) : Phase) ((x, w) : Phase) = ‖v - w‖ := by
  unfold phaseDist phaseNorm phaseNormSq
  simp

lemma landauIntegrandAux_le_lipschitz {f : ℝ → Phase → ℝ} {s : ℝ}
    {L : ℝ} (hfpos : ∀ x v : Pos, 0 < f s (x, v))
    (hscoreLip : ∀ x v w : Pos,
      ‖velocityScore f s (x, v) - velocityScore f s (x, w)‖ ≤ L * ‖v - w‖)
    (x v w : Pos) :
    landauIntegrandAux f s x v w ≤
      f s (x, v) * f s (x, w) * L ^ 2 * ‖v - w‖ := by
  unfold landauIntegrandAux
  have hfv : 0 ≤ f s (x, v) := le_of_lt (hfpos x v)
  have hfw : 0 ≤ f s (x, w) := le_of_lt (hfpos x w)
  by_cases hvw : v = w
  · subst hvw
    simp
  · have hnormpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
    have hPle : ‖softPerpProjectionAux (v - w)
        (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ≤
        ‖velocityScore f s (x, v) - velocityScore f s (x, w)‖ :=
      norm_softPerpProjectionAux_apply_le _ _
    have hPsq : ‖softPerpProjectionAux (v - w)
        (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 ≤
        ‖velocityScore f s (x, v) - velocityScore f s (x, w)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hPle 2
    have hAsq : ‖velocityScore f s (x, v) - velocityScore f s (x, w)‖ ^ 2 ≤
        (L * ‖v - w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hscoreLip x v w) 2
    have hprod_nonneg : 0 ≤ f s (x, v) * f s (x, w) := mul_nonneg hfv hfw
    have hnum : f s (x, v) * f s (x, w) *
        ‖softPerpProjectionAux (v - w)
          (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 ≤
        f s (x, v) * f s (x, w) * (L ^ 2 * ‖v - w‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (hPsq.trans hAsq) hprod_nonneg
      have heq : (L * ‖v - w‖) ^ 2 = L ^ 2 * ‖v - w‖ ^ 2 := by ring
      rwa [heq] at h
    apply (div_le_iff₀ hnormpos).mpr
    have hrw : f s (x, v) * f s (x, w) * L ^ 2 * ‖v - w‖ * ‖v - w‖ =
        f s (x, v) * f s (x, w) * (L ^ 2 * ‖v - w‖ ^ 2) := by ring
    rw [hrw]
    exact hnum

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma split_six_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + a) ^ 2 * (1 + b) ^ 4 ≤ (1 + a + b) ^ (6 : ℕ) := by
  have h1a : 0 ≤ 1 + a := by linarith
  have h1b : 0 ≤ 1 + b := by linarith
  have hD : 0 ≤ 1 + a + b := by linarith
  have hA : 1 + a ≤ 1 + a + b := by linarith
  have hB : 1 + b ≤ 1 + a + b := by linarith
  have h2 : (1 + a) ^ 2 ≤ (1 + a + b) ^ 2 :=
    pow_le_pow_left₀ h1a hA 2
  have h4 : (1 + b) ^ 4 ≤ (1 + a + b) ^ 4 :=
    pow_le_pow_left₀ h1b hB 4
  have hprod := mul_le_mul h2 h4 (by positivity) (by positivity)
  calc
    (1 + a) ^ 2 * (1 + b) ^ 4 ≤ (1 + a + b) ^ 2 * (1 + a + b) ^ 4 := hprod
    _ = (1 + a + b) ^ (6 : ℕ) := by ring

lemma soft_value_bound_exp6 {T0 : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ}
    (hreg : SoftRegularity T0 f) (hs : s ∈ softTimeInterval T0)
    (hpos : ∀ z : Phase, 0 < f s z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : Pos,
      f s (x, v) ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hdec⟩ := hreg.rapid_decay 0 (by norm_num) 12
  refine ⟨C, hC, ?_⟩
  intro x v
  let z : Phase := (x, v)
  have hdz := hdec s hs z
  rw [norm_iteratedFDeriv_zero] at hdz
  have hnorm : ‖f s z‖ = f s z := by
    rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
  rw [hnorm] at hdz
  have hbracket : japaneseBracket z ^ (12 : ℕ) = (1 + phaseNormSq z) ^ (6 : ℕ) := by
    calc
      japaneseBracket z ^ (12 : ℕ) = (japaneseBracket z ^ 2) ^ (6 : ℕ) := by ring
      _ = (1 + phaseNormSq z) ^ (6 : ℕ) := by rw [japaneseBracket_sq]
  rw [hbracket] at hdz
  set A : ℝ := 1 + ‖x‖ ^ 2 with hAdef
  set Bv : ℝ := 1 + ‖v‖ ^ 2 with hBdef
  have hApos : 0 < A := by positivity
  have hBpos : 0 < Bv := by positivity
  have hsplit : A ^ 2 * Bv ^ 4 ≤ (1 + phaseNormSq z) ^ (6 : ℕ) := by
    have h := split_six_le (‖x‖ ^ 2) (‖v‖ ^ 2) (sq_nonneg _) (sq_nonneg _)
    have hzsq : phaseNormSq z = ‖x‖ ^ 2 + ‖v‖ ^ 2 := by simp [z, phaseNormSq]
    simpa [A, Bv, hzsq, add_assoc] using h
  have hprodpos : 0 < A ^ 2 * Bv ^ 4 := by positivity
  have hle1 : f s z * (A ^ 2 * Bv ^ 4) ≤ C := by
    calc
      f s z * (A ^ 2 * Bv ^ 4) ≤ f s z * (1 + phaseNormSq z) ^ (6 : ℕ) :=
        mul_le_mul_of_nonneg_left hsplit (le_of_lt (hpos z))
      _ = (1 + phaseNormSq z) ^ (6 : ℕ) * f s z := by ring
      _ ≤ C := hdz
  have hle2 : f s (x, v) ≤ C / (A ^ 2 * Bv ^ 4) := by
    rw [le_div_iff₀ hprodpos]
    simpa [z, mul_comm, mul_left_comm, mul_assoc] using hle1
  have hrpow : C / (A ^ 2 * Bv ^ 4) = C * A ^ (-2 : ℝ) * Bv ^ (-4 : ℝ) := by
    have hAeq : A ^ (-2 : ℝ) = (A ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hApos.le,
        Real.rpow_natCast]
    have hBeq : Bv ^ (-4 : ℝ) = (Bv ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hBpos.le,
        Real.rpow_natCast]
    rw [hAeq, hBeq]
    field_simp [hApos.ne', hBpos.ne']
  rw [hrpow] at hle2
  simpa [z, A, Bv] using hle2

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma one_add_norm_mul_rpow_neg_four_le (v : Pos) :
    (1 + ‖v‖) * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) ≤
      2 * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) := by
  set B : ℝ := 1 + ‖v‖ ^ 2 with hB
  have hBpos : 0 < B := by positivity
  have h4 : B ^ (-4 : ℝ) = (B ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hBpos.le,
      Real.rpow_natCast]
  have h3 : B ^ (-3 : ℝ) = (B ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hBpos.le,
      Real.rpow_natCast]
  rw [h4, h3]
  have hr : 0 ≤ ‖v‖ := norm_nonneg _
  have hle : 1 + ‖v‖ ≤ 2 * B := by
    rw [hB]
    nlinarith [sq_nonneg (4 * ‖v‖ - 1), sq_nonneg ‖v‖]
  calc
    (1 + ‖v‖) * (B ^ 4)⁻¹ ≤ (2 * B) * (B ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 * (B ^ 3)⁻¹ := by
      field_simp [hBpos.ne']

lemma soft_majorant_bound {f : ℝ → Phase → ℝ} {s : ℝ}
    {C0 L : ℝ} (hC0 : 0 ≤ C0)
    (hfpos : ∀ z : Phase, 0 < f s z)
    (hval : ∀ x v : Pos,
      f s (x, v) ≤ C0 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
    (hscoreLip : ∀ x v w : Pos,
      ‖velocityScore f s (x, v) - velocityScore f s (x, w)‖ ≤ L * ‖v - w‖)
    (x v w : Pos) :
    landauIntegrandAux f s x v w ≤
      (4 * C0 ^ 2 * L ^ 2) * (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) *
        ((1 + ‖v‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ)) := by
  have hfpos2 : ∀ x v : Pos, 0 < f s (x, v) := fun x v => hfpos (x, v)
  have h1 := landauIntegrandAux_le_lipschitz hfpos2 hscoreLip x v w
  have hfv := hval x v
  have hfw := hval x w
  set Ax : ℝ := (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)
  set Bv4 : ℝ := (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
  set Bw4 : ℝ := (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)
  set Bv3 : ℝ := (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)
  set Bw3 : ℝ := (1 + ‖w‖ ^ 2) ^ (-3 : ℝ)
  have hAx0 : 0 ≤ Ax := by positivity
  have hBv40 : 0 ≤ Bv4 := by positivity
  have hBw40 : 0 ≤ Bw4 := by positivity
  have hBv30 : 0 ≤ Bv3 := by positivity
  have hBw30 : 0 ≤ Bw3 := by positivity
  have hfv0 : 0 ≤ f s (x, v) := le_of_lt (hfpos (x, v))
  have hfw0 : 0 ≤ f s (x, w) := le_of_lt (hfpos (x, w))
  have hfv_le : f s (x, v) ≤ C0 * Ax * Bv4 := by simpa [Ax, Bv4] using hfv
  have hfw_le : f s (x, w) ≤ C0 * Ax * Bw4 := by simpa [Ax, Bw4] using hfw
  have hprod_le : f s (x, v) * f s (x, w) ≤
      (C0 * Ax * Bv4) * (C0 * Ax * Bw4) :=
    mul_le_mul hfv_le hfw_le hfw0 (by positivity)
  have hnorm_le : ‖v - w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖) := by
    have hsub := norm_sub_le v w
    have hv0 := norm_nonneg v
    have hw0 := norm_nonneg w
    nlinarith
  have hL2 : 0 ≤ L ^ 2 := by positivity
  have h2 : f s (x, v) * f s (x, w) * L ^ 2 * ‖v - w‖ ≤
      (C0 * Ax * Bv4) * (C0 * Ax * Bw4) * L ^ 2 * ((1 + ‖v‖) * (1 + ‖w‖)) := by
    have hstep1 : f s (x, v) * f s (x, w) * L ^ 2 ≤
        (C0 * Ax * Bv4) * (C0 * Ax * Bw4) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_right hprod_le hL2
      simpa [mul_assoc] using this
    have hstep2 := mul_le_mul hstep1 hnorm_le (norm_nonneg _) (by positivity)
    simpa [mul_assoc] using hstep2
  have hv_help := one_add_norm_mul_rpow_neg_four_le v
  have hw_help := one_add_norm_mul_rpow_neg_four_le w
  have hv_help' : (1 + ‖v‖) * Bv4 ≤ 2 * Bv3 := by simpa [Bv4, Bv3] using hv_help
  have hw_help' : (1 + ‖w‖) * Bw4 ≤ 2 * Bw3 := by simpa [Bw4, Bw3] using hw_help
  have h3 : (C0 * Ax * Bv4) * (C0 * Ax * Bw4) * L ^ 2 * ((1 + ‖v‖) * (1 + ‖w‖)) ≤
      (4 * C0 ^ 2 * L ^ 2) * (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) * (Bv3 * Bw3) := by
    have hrearr : (C0 * Ax * Bv4) * (C0 * Ax * Bw4) * L ^ 2 * ((1 + ‖v‖) * (1 + ‖w‖)) =
        (C0 * C0 * L ^ 2) * (Ax * Ax) * (((1 + ‖v‖) * Bv4) * ((1 + ‖w‖) * Bw4)) := by ring
    rw [hrearr]
    have hAx2 : Ax * Ax = (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) := by
      dsimp [Ax]
      have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
      rw [← Real.rpow_add hpos]
      norm_num
    have hprod_help : ((1 + ‖v‖) * Bv4) * ((1 + ‖w‖) * Bw4) ≤ (2 * Bv3) * (2 * Bw3) := by
      exact mul_le_mul hv_help' hw_help' (by positivity) (by positivity)
    have hcoef0 : 0 ≤ C0 * C0 * L ^ 2 * (Ax * Ax) := by positivity
    calc
      (C0 * C0 * L ^ 2) * (Ax * Ax) * (((1 + ‖v‖) * Bv4) * ((1 + ‖w‖) * Bw4))
          ≤ (C0 * C0 * L ^ 2) * (Ax * Ax) * ((2 * Bv3) * (2 * Bw3)) :=
        mul_le_mul_of_nonneg_left hprod_help hcoef0
      _ = (4 * C0 ^ 2 * L ^ 2) * (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) * (Bv3 * Bw3) := by
        rw [← hAx2]
        ring
  exact h1.trans (h2.trans h3)

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma measurable_landauIntegrandAux {f : ℝ → Phase → ℝ} {s : ℝ}
    (hfcont : Continuous (f s)) (hψcont : Continuous (velocityScore f s)) :
    Measurable (fun p : Pos × (Pos × Pos) =>
      landauIntegrandAux f s p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : Pos × (Pos × Pos) =>
      landauIntegrandAux f s p.1 p.2.1 p.2.2) =
      fun p : Pos × (Pos × Pos) =>
        f s (p.1, p.2.1) * f s (p.1, p.2.2) *
          ‖softPerpProjectionAux (p.2.1 - p.2.2)
            (velocityScore f s (p.1, p.2.1) - velocityScore f s (p.1, p.2.2))‖ ^ 2 /
          ‖p.2.1 - p.2.2‖ := rfl
  rw [hfun]
  simp only [softPerpProjectionAux_apply]
  fun_prop

lemma integrable_landauIntegrandAux_prod {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Integrable (fun p : Pos × (Pos × Pos) =>
      landauIntegrandAux f s p.1 p.2.1 p.2.2)
      ((volume : Measure Pos).prod
        ((volume : Measure Pos).prod (volume : Measure Pos))) := by
  have hfpos : ∀ z : Phase, 0 < f s z := fun z =>
    SoftProfileCoulomb.positive_at hf hs z
  obtain ⟨C0, hC0, hval⟩ :=
    soft_value_bound_exp6 hf.regularity hs hfpos
  obtain ⟨L, hL0, hL⟩ := hf.score_boundedLipschitz.lipschitz
  have hscoreLip : ∀ x v w : Pos,
      ‖velocityScore f s (x, v) - velocityScore f s (x, w)‖ ≤ L * ‖v - w‖ := by
    intro x v w
    have h := hL s hs ((x, v) : Phase) ((x, w) : Phase)
    rwa [phaseDist_same_position] at h
  let gr : Pos → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (-4 : ℝ)
  let gv : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)
  have hxInt : Integrable gr (volume : Measure Pos) := by
    simpa [gr] using (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num))
  have hvInt : Integrable gv (volume : Measure Pos) := by
    simpa [gv] using (integrable_one_add_norm_sq_rpow_neg (p := 3) (by norm_num))
  have hvwInt : Integrable (fun q : Pos × Pos => gv q.1 * gv q.2)
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    hvInt.mul_prod hvInt
  have h3Int : Integrable
      (fun p : Pos × (Pos × Pos) => gr p.1 * (gv p.2.1 * gv p.2.2))
      ((volume : Measure Pos).prod
        ((volume : Measure Pos).prod (volume : Measure Pos))) :=
    hxInt.mul_prod hvwInt
  have hmajInt : Integrable
      (fun p : Pos × (Pos × Pos) =>
        (4 * C0 ^ 2 * L ^ 2) * (gr p.1 * (gv p.2.1 * gv p.2.2)))
      ((volume : Measure Pos).prod
        ((volume : Measure Pos).prod (volume : Measure Pos))) :=
    h3Int.const_mul (4 * C0 ^ 2 * L ^ 2)
  have hfcont : Continuous (f s) := (hf.regularity.slice_contDiff s hs).continuous
  have hψcont : Continuous (velocityScore f s) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  refine hmajInt.mono' ?_ ?_
  · exact (measurable_landauIntegrandAux hfcont hψcont).aestronglyMeasurable
  · filter_upwards with p
    have hnonneg : 0 ≤ landauIntegrandAux f s p.1 p.2.1 p.2.2 :=
      landauIntegrandAux_nonneg (le_of_lt (hfpos (p.1, p.2.1)))
        (le_of_lt (hfpos (p.1, p.2.2)))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hbound := soft_majorant_bound (f := f) (s := s)
      (C0 := C0) (L := L) hC0 hfpos hval hscoreLip p.1 p.2.1 p.2.2
    simpa [gr, gv, mul_assoc] using hbound

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

lemma landauIntegrandAux_continuousAt {f : ℝ → Phase → ℝ} {s : ℝ}
    (hfcont : Continuous (f s)) (hψcont : Continuous (velocityScore f s))
    {x0 v0 w0 : Pos} (hvw : v0 ≠ w0) :
    ContinuousAt (fun p : Pos × (Pos × Pos) =>
      landauIntegrandAux f s p.1 p.2.1 p.2.2) (x0, (v0, w0)) := by
  let p0 : Pos × (Pos × Pos) := (x0, (v0, w0))
  have hfst : ContinuousAt (fun p : Pos × (Pos × Pos) => p.1) p0 :=
    continuousAt_fst
  have hsnd : ContinuousAt (fun p : Pos × (Pos × Pos) => p.2) p0 :=
    continuousAt_snd
  have hv : ContinuousAt (fun p : Pos × (Pos × Pos) => p.2.1) p0 :=
    continuousAt_fst.comp hsnd
  have hw : ContinuousAt (fun p : Pos × (Pos × Pos) => p.2.2) p0 :=
    continuousAt_snd.comp hsnd
  have hxv : ContinuousAt (fun p : Pos × (Pos × Pos) => (p.1, p.2.1)) p0 :=
    hfst.prodMk hv
  have hxw : ContinuousAt (fun p : Pos × (Pos × Pos) => (p.1, p.2.2)) p0 :=
    hfst.prodMk hw
  have hf1 : ContinuousAt (fun p : Pos × (Pos × Pos) => f s (p.1, p.2.1)) p0 :=
    hfcont.continuousAt.comp hxv
  have hf2 : ContinuousAt (fun p : Pos × (Pos × Pos) => f s (p.1, p.2.2)) p0 :=
    hfcont.continuousAt.comp hxw
  have hψ1 : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      velocityScore f s (p.1, p.2.1)) p0 :=
    hψcont.continuousAt.comp hxv
  have hψ2 : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      velocityScore f s (p.1, p.2.2)) p0 :=
    hψcont.continuousAt.comp hxw
  have hA : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      velocityScore f s (p.1, p.2.1) - velocityScore f s (p.1, p.2.2)) p0 :=
    hψ1.sub hψ2
  have hd : ContinuousAt (fun p : Pos × (Pos × Pos) => p.2.1 - p.2.2) p0 :=
    hv.sub hw
  have hSPfun : ContinuousAt (fun q : Pos × Pos => softPerpProjectionAux q.1 q.2)
      (v0 - w0, velocityScore f s (x0, v0) - velocityScore f s (x0, w0)) := by
    have hformula : (fun q : Pos × Pos => softPerpProjectionAux q.1 q.2) =
        fun q : Pos × Pos =>
          q.2 - ((‖q.1‖ ^ 2)⁻¹ * ⟪q.1, q.2⟫_ℝ) • q.1 := by
      funext q
      exact softPerpProjectionAux_apply q.1 q.2
    rw [hformula]
    have hw0 : ‖v0 - w0‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw))
    fun_prop
  have hpair : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      (p.2.1 - p.2.2,
        velocityScore f s (p.1, p.2.1) - velocityScore f s (p.1, p.2.2))) p0 :=
    hd.prodMk hA
  have hSP : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      softPerpProjectionAux (p.2.1 - p.2.2)
        (velocityScore f s (p.1, p.2.1) - velocityScore f s (p.1, p.2.2))) p0 := by
    have hcomp := hSPfun.comp (f := fun p : Pos × (Pos × Pos) =>
      (p.2.1 - p.2.2,
        velocityScore f s (p.1, p.2.1) - velocityScore f s (p.1, p.2.2)))
      (x := p0) hpair
    simpa [Function.comp_def, p0] using hcomp
  have hdenAt : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      ‖p.2.1 - p.2.2‖) p0 := hd.norm
  have hdenNe : (fun p : Pos × (Pos × Pos) => ‖p.2.1 - p.2.2‖) p0 ≠ 0 := by
    change ‖v0 - w0‖ ≠ 0
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw)
  have hfull : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      f s (p.1, p.2.1) * f s (p.1, p.2.2) *
        ‖softPerpProjectionAux (p.2.1 - p.2.2)
          (velocityScore f s (p.1, p.2.1) - velocityScore f s (p.1, p.2.2))‖ ^ 2 /
        ‖p.2.1 - p.2.2‖) p0 :=
    ((hf1.mul hf2).mul (hSP.norm.pow 2)).div₀ hdenAt hdenNe
  change ContinuousAt (fun p : Pos × (Pos × Pos) =>
      f s (p.1, p.2.1) * f s (p.1, p.2.2) *
        ‖softPerpProjectionAux (p.2.1 - p.2.2)
          (velocityScore f s (p.1, p.2.1) - velocityScore f s (p.1, p.2.2))‖ ^ 2 /
        ‖p.2.1 - p.2.2‖) p0
  exact hfull

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

open Filter Topology in
theorem landauCoefficientAux_pos_proof {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    0 < landauCoefficientAux f s := by
  obtain ⟨x0, v0, w0, hP⟩ :=
    exists_softPerpProjectionAux_velocityScore_ne_zero hf hs
  have hvw : v0 ≠ w0 := by
    intro h
    subst v0
    exact hP (by simp)
  have hfpos : ∀ z : Phase, 0 < f s z := fun z =>
    SoftProfileCoulomb.positive_at hf hs z
  have hden0 : 0 < ‖v0 - w0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
  have hPnorm0 : 0 < ‖softPerpProjectionAux (v0 - w0)
      (velocityScore f s (x0, v0) - velocityScore f s (x0, w0))‖ :=
    norm_pos_iff.mpr hP
  have hposval : 0 < landauIntegrandAux f s x0 v0 w0 := by
    unfold landauIntegrandAux
    exact div_pos (mul_pos (mul_pos (hfpos (x0, v0)) (hfpos (x0, w0)))
      (pow_pos hPnorm0 2)) hden0
  have hfcont : Continuous (f s) := (hf.regularity.slice_contDiff s hs).continuous
  have hψcont : Continuous (velocityScore f s) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hcontAt : ContinuousAt (fun p : Pos × (Pos × Pos) =>
      landauIntegrandAux f s p.1 p.2.1 p.2.2) (x0, (v0, w0)) :=
    landauIntegrandAux_continuousAt (x0 := x0) hfcont hψcont hvw
  let F : Pos × (Pos × Pos) → ℝ := fun p =>
    landauIntegrandAux f s p.1 p.2.1 p.2.2
  have hev : ∀ᶠ p in 𝓝 (x0, (v0, w0)), 0 < F p := by
    have hcontAtF : ContinuousAt F (x0, (v0, w0)) := by simpa [F] using hcontAt
    have hposF : 0 < F (x0, (v0, w0)) := by simpa [F] using hposval
    exact hcontAtF.eventually (isOpen_Ioi.mem_nhds hposF)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ0, hball⟩ := hev
  let Bx : Set Pos := Metric.ball x0 δ
  let Bv : Set Pos := Metric.ball v0 δ
  let Bw : Set Pos := Metric.ball w0 δ
  let B : Set (Pos × (Pos × Pos)) := Bx ×ˢ (Bv ×ˢ Bw)
  have hBsubset : B ⊆ Function.support F := by
    intro p hp
    rcases p with ⟨x, v, w⟩
    rcases hp with ⟨hx, hv, hw⟩
    have hx' : dist x x0 < δ := Metric.mem_ball.mp hx
    have hv' : dist v v0 < δ := Metric.mem_ball.mp hv
    have hw' : dist w w0 < δ := Metric.mem_ball.mp hw
    have hdist : dist (x, (v, w)) (x0, (v0, w0)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt hx' (max_lt hv' hw')
    have hpos := hball hdist
    exact Function.mem_support.mpr (ne_of_gt hpos)
  let μ3 : Measure (Pos × (Pos × Pos)) :=
    (volume : Measure Pos).prod ((volume : Measure Pos).prod (volume : Measure Pos))
  have hBpos : 0 < μ3 B := by
    have hxpos : 0 < (volume : Measure Pos) Bx :=
      Metric.measure_ball_pos volume x0 hδ0
    have hvpos : 0 < (volume : Measure Pos) Bv :=
      Metric.measure_ball_pos volume v0 hδ0
    have hwpos : 0 < (volume : Measure Pos) Bw :=
      Metric.measure_ball_pos volume w0 hδ0
    have hcalc : μ3 B = (volume : Measure Pos) Bx *
        ((volume : Measure Pos) Bv * (volume : Measure Pos) Bw) := by
      dsimp [μ3, B]
      rw [Measure.prod_prod, Measure.prod_prod]
    rw [hcalc]
    exact ENNReal.mul_pos (ne_of_gt hxpos)
      (ne_of_gt (ENNReal.mul_pos (ne_of_gt hvpos) (ne_of_gt hwpos)))
  have hSupportPos : 0 < μ3 (Function.support F) :=
    lt_of_lt_of_le hBpos (measure_mono hBsubset)
  have hFint : Integrable F μ3 :=
    integrable_landauIntegrandAux_prod hf hs
  have hFnonneg : 0 ≤ F := by
    intro p
    exact landauIntegrandAux_nonneg (le_of_lt (hfpos (p.1, p.2.1)))
      (le_of_lt (hfpos (p.1, p.2.2)))
  have hIntPos : 0 < ∫ p, F p ∂μ3 :=
    (integral_pos_iff_support_of_nonneg hFnonneg hFint).mpr hSupportPos
  have hFub1 : ∫ p, F p ∂μ3 =
      ∫ x : Pos, ∫ q : Pos × Pos, F (x, q) ∂
        ((volume : Measure Pos).prod (volume : Measure Pos)) ∂
        (volume : Measure Pos) := by
    simpa [μ3] using (integral_prod F hFint)
  have hsliceInt : ∀ᵐ x : Pos ∂(volume : Measure Pos),
      Integrable (fun q : Pos × Pos => F (x, q))
        ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    hFint.prod_right_ae
  have hFub2 : ∫ x : Pos, ∫ q : Pos × Pos, F (x, q) ∂
        ((volume : Measure Pos).prod (volume : Measure Pos)) ∂
        (volume : Measure Pos) =
      ∫ x : Pos, ∫ v : Pos, ∫ w : Pos,
        landauIntegrandAux f s x v w ∂(volume : Measure Pos) ∂
          (volume : Measure Pos) ∂(volume : Measure Pos) := by
    refine integral_congr_ae ?_
    filter_upwards [hsliceInt] with x hxInt
    have hprod := integral_prod (fun q : Pos × Pos => F (x, q)) hxInt
    simpa [F] using hprod
  have hcoeff_eq : ∫ p, F p ∂μ3 = landauCoefficientAux f s := by
    rw [hFub1, hFub2]
    simp [landauCoefficientAux]
  rw [← hcoeff_eq]
  exact hIntPos

end RieszChaos.ProofsB

