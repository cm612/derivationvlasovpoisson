module

public import RieszChaos.Proofs.HSpath
public import RieszChaos.Proofs.KleinMass
public import RieszChaos.Proofs.RegBackwardData

/-!
# Backward trace-log identity, part 2: spectral data and the Klein sandwich

Generic lemmas for `m(A_s)` with `A_s = -P_R UR s t`:

* `bt_spectral`: each `A_s` has a spectral resolution (copy of `bd_spectral_of_prop`);
* `bt_linear_eq`: the Klein linear term is a Hilbert–Schmidt pairing with `G`;
* `bt_sandwich`: the two-sided Klein estimate for `m`;
* `bt_G_eigen`: `G = ½ A M^{-1}` acts on the eigenbasis of `A` as `km_dg`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

/-- Spectral resolution of `A_{s,t} = -P_{s,t}^R` for `s, t` in the time interval (copy of
`bd_spectral_of_prop` at base point `s`). -/
theorem bt_spectral {μ : Measure Phase} {S : Set ℝ}
    {K : ℝ → Phase → Phase → ℝ} {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hU : IsLinearisedPropagator S K T U)
    {s : ℝ} (hs : s ∈ S) {t : ℝ} (ht : t ∈ S) (hHS : IsHilbertSchmidt (-P_R U s t)) :
    Nonempty (HasSpectralResolution (-P_R U s t)) := by
  have hsa : IsSelfAdjoint (-P_R U s t) := by
    unfold P_R
    have hB : IsSelfAdjoint (ContinuousLinearMap.adjoint (U t s) ∘L U t s) := by
      have h := IsSelfAdjoint.star_mul_self (U t s)
      rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at h
    exact (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hB).neg
  have hpos : ∀ x : Lp ℝ 2 μ, x ≠ 0 → 0 < ⟪x, x⟫_ℝ + ⟪(-P_R U s t) x, x⟫_ℝ := by
    intro x hx
    have hcomp := hU.composition s hs t ht s hs
    have hid := hU.identity s hs
    have hinv : ∀ y : Lp ℝ 2 μ, U s t (U t s y) = y := fun y => by
      have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L y) (hcomp.trans hid)
      simpa using this
    have hUx : U t s x ≠ 0 := fun h => hx (by rw [← hinv x, h, map_zero])
    have hnum : 0 < ‖U t s x‖ ^ 2 := pow_pos (norm_pos_iff.2 hUx) 2
    have e : (-P_R U s t) x = ContinuousLinearMap.adjoint (U t s) (U t s x) - x := by
      simp [P_R] <;> abel
    have key : ⟪x, x⟫_ℝ + ⟪(-P_R U s t) x, x⟫_ℝ = ‖U t s x‖ ^ 2 := by
      rw [e, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
      simp only [real_inner_self_eq_norm_sq]
      ring
    rw [key]
    exact hnum
  exact exists_spectralResolution_of_quadratic_pos (-P_R U s t) hHS hsa hpos

section Klein

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Klein linear term is the Hilbert–Schmidt pairing of `G` with `B - A`, computed in
the eigenbasis of `A`. -/
theorem bt_linear_eq (A B G : E →L[ℝ] E) (res : HasSpectralResolution A)
    {κ : Type*} (e : HilbertBasis κ ℝ E)
    (hG : IsHilbertSchmidt G) (hBA : IsHilbertSchmidt (B - A))
    (hGe : ∀ i, G (res.b i) = km_dg (res.lam i) • res.b i) :
    ⟪hlJ e G, hlJ e (B - A)⟫_ℝ =
      ∑' i, km_dg (res.lam i) * (⟪res.b i, B (res.b i)⟫_ℝ - res.lam i) := by
  rw [hl_inner_basis hG hBA e res.b, hl_inner_eq_tsum hG hBA res.b]
  refine tsum_congr fun i => ?_
  have hb1 : ⟪res.b i, res.b i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, res.b.orthonormal.1 i]; norm_num
  have hAb : ⟪res.b i, A (res.b i)⟫_ℝ = res.lam i := by
    rw [res.eigen i, real_inner_smul_right, hb1, mul_one]
  rw [hGe i, real_inner_smul_left]
  rw [show ((B - A) (res.b i)) = B (res.b i) - A (res.b i) from rfl, inner_sub_right, hAb]

/-- The Klein two-sided estimate for `m`, with the Hilbert–Schmidt pairings `G_A`, `G_B`. -/
theorem bt_sandwich (A B G_A G_B : E →L[ℝ] E) (resA : HasSpectralResolution A)
    (resB : HasSpectralResolution B) {κ : Type*} (e : HilbertBasis κ ℝ E)
    (hGA : IsHilbertSchmidt G_A) (hGB : IsHilbertSchmidt G_B) (hBA : IsHilbertSchmidt (B - A))
    (hGAe : ∀ i, G_A (resA.b i) = km_dg (resA.lam i) • resA.b i)
    (hGBe : ∀ j, G_B (resB.b j) = km_dg (resB.lam j) • resB.b j) :
    ⟪hlJ e G_A, hlJ e (B - A)⟫_ℝ ≤ RieszChaos.m B - RieszChaos.m A ∧
      RieszChaos.m B - RieszChaos.m A ≤ ⟪hlJ e G_B, hlJ e (B - A)⟫_ℝ := by
  have hAB : IsHilbertSchmidt (A - B) := by
    have := hl_isHilbertSchmidt_neg hBA
    rwa [neg_sub] at this
  have hneg : A - B = -(B - A) := (neg_sub B A).symm
  have hkA := km_klein_mass A B resA resB
  have hkB := km_klein_mass B A resB resA
  have hL1 := bt_linear_eq A B G_A resA e hGA hBA hGAe
  have hL2 := bt_linear_eq B A G_B resB e hGB hAB hGBe
  have hJneg : hlJ e (A - B) = -hlJ e (B - A) := by
    rw [hneg, hl_neg hBA e]
  constructor
  · rw [hL1]
    linarith [hkA.2]
  · rw [hJneg, inner_neg_right] at hL2
    have h2 : RieszChaos.m B + ∑' j, km_dg (resB.lam j) * (⟪resB.b j, A (resB.b j)⟫_ℝ - resB.lam j)
        ≤ RieszChaos.m A := hkB.2
    rw [← hL2] at h2
    linarith

/-- The Newton operator `G = ½ A M^{-1}` acts diagonally on the eigenbasis of `A`, with
eigenvalues `km_dg`, when `M^{-1}` is a left inverse of `1 + A`. -/
theorem bt_G_eigen (A Minv : E →L[ℝ] E) (res : HasSpectralResolution A)
    (hMinv : Minv * (1 + A) = 1) (i : res.ι) :
    ((1 / 2 : ℝ) • (A ∘L Minv)) (res.b i) = km_dg (res.lam i) • res.b i := by
  have hpos : (1 + res.lam i) ≠ 0 := by linarith [res.one_add_pos i]
  have hMb : (1 + A) (res.b i) = (1 + res.lam i) • res.b i := by
    simp [res.eigen i, add_smul]
  have hMinvb : Minv (res.b i) = (1 + res.lam i)⁻¹ • res.b i := by
    have h1 : Minv ((1 + A) (res.b i)) = res.b i := by
      have := congrArg (fun L : E →L[ℝ] E => L (res.b i)) hMinv
      simpa using this
    rw [hMb, map_smul] at h1
    calc Minv (res.b i) = (1 + res.lam i)⁻¹ • ((1 + res.lam i) • Minv (res.b i)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
      _ = (1 + res.lam i)⁻¹ • res.b i := by rw [h1]
  show (1 / 2 : ℝ) • A (Minv (res.b i)) = _
  rw [hMinvb, map_smul, res.eigen i]
  simp only [smul_smul]
  congr 1
  unfold km_dg
  ring

end Klein

section Alg

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Abstract trace-pairing identity: with `N` a two-sided inverse of `M`, `M` self-adjoint and
commuting with the self-adjoint `A`, `⟪J((A N)/2), J(T^* M + M T)⟫ = ⟪J A, J T⟫`. -/
theorem bt_inner_alg {κ : Type*} (A M N T : E →L[ℝ] E) (e : HilbertBasis κ ℝ E)
    (hA : IsHilbertSchmidt A) (hT : IsHilbertSchmidt T) (hMN : M * N = 1) (hNM : N * M = 1)
    (hMa : M† = M) (hAa : A† = A) (hMA : M * A = A * M) :
    ⟪hlJ e ((1 / 2 : ℝ) • (A ∘L N)), hlJ e (T† ∘L M + M ∘L T)⟫_ℝ = ⟪hlJ e A, hlJ e T⟫_ℝ := by
  have hY : IsHilbertSchmidt (A ∘L N) := hl_isHilbertSchmidt_comp_right hA N
  have h1 : IsHilbertSchmidt (T† ∘L M) :=
    hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint hT) M
  have h2 : IsHilbertSchmidt (M ∘L T) := hl_isHilbertSchmidt_comp_left M hT
  have t1 : ⟪hlJ e (A ∘L N), hlJ e (T† ∘L M)⟫_ℝ = ⟪hlJ e A, hlJ e T⟫_ℝ := by
    have hYM : (A ∘L N) ∘L M = A := by
      show A * N * M = A
      rw [mul_assoc, hNM, mul_one]
    rw [real_inner_comm, hl_inner_comp_right M (hl_isHilbertSchmidt_adjoint hT) hY e, hMa,
      hYM, hl_inner_adjoint_right hT hA e, hAa, real_inner_comm]
  have t2 : ⟪hlJ e (A ∘L N), hlJ e (M ∘L T)⟫_ℝ = ⟪hlJ e A, hlJ e T⟫_ℝ := by
    have hMAN : M† ∘L (A ∘L N) = A := by
      show M† * (A * N) = A
      rw [hMa, ← mul_assoc, hMA, mul_assoc, hMN, mul_one]
    rw [real_inner_comm, hl_inner_comp_left M hT hY e, hMAN, real_inner_comm]
  rw [hl_smul hY (1 / 2) e, hl_add h1 h2 e, real_inner_smul_left, inner_add_right, t1, t2]
  ring

end Alg

section Spec

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}

/-- The concrete trace-pairing identity `⟪J G_s, J X_s⟫ = ⟪J A_s, J T_s⟫`. -/
theorem bt_inner_eq (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    {κ : Type*} (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ =
      ⟪hlJ e (-P_R D.UR s t), hlJ e (D.TR s)⟫_ℝ := by
  have hu := hp_isUnit_one_sub D hs ht
  have hMN : (1 - P_R D.UR s t) * Ring.inverse (1 - P_R D.UR s t) = 1 :=
    Ring.mul_inverse_cancel _ hu
  have hNM : Ring.inverse (1 - P_R D.UR s t) * (1 - P_R D.UR s t) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hPa : (P_R D.UR s t)† = P_R D.UR s t := by
    unfold P_R
    rw [map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hMa : (1 - P_R D.UR s t)† = 1 - P_R D.UR s t := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hPa]
  have hAa : (-P_R D.UR s t)† = -P_R D.UR s t := by
    rw [map_neg, hPa]
  have hMA : (1 - P_R D.UR s t) * (-P_R D.UR s t) = (-P_R D.UR s t) * (1 - P_R D.UR s t) := by
    noncomm_ring
  have hA := hl_isHilbertSchmidt_neg (hp_P_hs hbase D hs ht)
  have hT := hp_TR_hs hα hbase hχ hR D hs
  exact bt_inner_alg (-P_R D.UR s t) (1 - P_R D.UR s t) (Ring.inverse (1 - P_R D.UR s t))
    (D.TR s) e hA hT hMN hNM hMa hAa hMA

/-- Operator `G_{s,t} = ½ A M^{-1}` is Hilbert–Schmidt. -/
theorem hp_G_hs (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (hp_G D s t) :=
  hl_isHilbertSchmidt_smul (hl_isHilbertSchmidt_comp_right
    (hl_isHilbertSchmidt_neg (hp_P_hs hbase D hs ht)) _) _

/-- Eigen-identity of `G` on the spectral basis of `A_{r,t} = -P_{r,t}`. -/
theorem hp_G_eigen (hbase : BaseProfile α T f) (D : RegularisedBackwardData α T f χ R)
    {r t : ℝ} (hr : r ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (res : HasSpectralResolution (-P_R D.UR r t)) (i : res.ι) :
    hp_G D r t (res.b i) = km_dg (res.lam i) • res.b i := by
  have hu := hp_isUnit_one_sub D hr ht
  have hM : Ring.inverse (1 - P_R D.UR r t) * (1 + -P_R D.UR r t) = 1 := by
    rw [← sub_eq_add_neg]
    exact Ring.inverse_mul_cancel _ hu
  exact bt_G_eigen (-P_R D.UR r t) _ res hM i

/-- Continuity of `s ↦ ½ A M^{-1}` pairing: a helper for the squeeze. -/
theorem hp_eventually_nhdsWithin {S : Set ℝ} {s : ℝ} {P : ℝ → Prop}
    (h : ∃ δ > 0, ∀ x ∈ S, |x - s| < δ → P x) : ∀ᶠ x in 𝓝[S] s, P x := by
  obtain ⟨δ, hδ, hP⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨δ, hδ, fun y hy hyS => hP y hyS (by rwa [Real.dist_eq] at hy)⟩

/-- **Derivative of the trace-log functional along the backward path.** For `t` in the time
interval and `s ∈ [0,t]`, `s ↦ m(A_{s,t})` has derivative `⟪J G_s, J X_s⟫` within `[0,t]`. -/
theorem bt_deriv (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r => RieszChaos.m (-P_R D.UR r t))
      ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ (Icc 0 t) s := by
  have hsP : ∀ r ∈ Icc 0 t, r ∈ profileTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hsP' : s ∈ profileTimeInterval T := hsP s hs
  have hres : ∀ r ∈ Icc 0 t, Nonempty (HasSpectralResolution (-P_R D.UR r t)) := fun r hr =>
    bt_spectral D.regularisedPropagator (hsP r hr) ht
      (hl_isHilbertSchmidt_neg (hp_P_hs hbase D (hsP r hr) ht))
  -- the Klein sandwich for `m` at `s` and any `r ∈ [0,t]`
  have hsand : ∀ r ∈ Icc 0 t,
      ⟪hlJ e (hp_G D s t), hlJ e (-P_R D.UR r t - -P_R D.UR s t)⟫_ℝ ≤
          RieszChaos.m (-P_R D.UR r t) - RieszChaos.m (-P_R D.UR s t) ∧
        RieszChaos.m (-P_R D.UR r t) - RieszChaos.m (-P_R D.UR s t) ≤
          ⟪hlJ e (hp_G D r t), hlJ e (-P_R D.UR r t - -P_R D.UR s t)⟫_ℝ := by
    intro r hr
    have hBA := hl_isHilbertSchmidt_sub
      (hl_isHilbertSchmidt_neg (hp_P_hs hbase D (hsP r hr) ht))
      (hl_isHilbertSchmidt_neg (hp_P_hs hbase D hsP' ht))
    exact bt_sandwich (-P_R D.UR s t) (-P_R D.UR r t) (hp_G D s t) (hp_G D r t)
      (hres s hs).some (hres r hr).some e (hp_G_hs hα hbase hχ hR D hsP' ht)
      (hp_G_hs hα hbase hχ hR D (hsP r hr) ht) hBA
      (hp_G_eigen hbase D hsP' ht (hres s hs).some)
      (hp_G_eigen hbase D (hsP r hr) ht (hres r hr).some)
  -- Taylor and continuity data at `s`
  have htay := hp_path_taylor hα hbase hχ hR D ht e s hs
  have hGc : ContinuousWithinAt (fun r => hlJ e (hp_G D r t)) (Icc 0 t) s :=
    ((hp_G_J_cont hα hbase hχ hR D ht e) s hsP').mono (fun r hr => hsP r hr)
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hgX : ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ = ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ := rfl
  obtain ⟨ε, hεpos, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ε ≤ c / (2 * (‖hlJ e (hp_G D s t)‖ + 1)) :=
    ⟨min (c / (2 * (‖hlJ e (hp_G D s t)‖ + 1))) 1, lt_min (by positivity) one_pos,
      min_le_right _ _, min_le_left _ _⟩
  obtain ⟨δ₁, hδ₁, hT⟩ := htay ε hεpos
  have hη : 0 < c / (2 * (‖hlJ e (hp_Xop D s t)‖ + 1)) := by positivity
  obtain ⟨δ₂, hδ₂, hG⟩ := Metric.continuousWithinAt_iff.1 hGc _ hη
  refine hp_eventually_nhdsWithin ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r' hr' hrδ => ?_⟩
  have hPr : IsHilbertSchmidt (-P_R D.UR r' t) :=
    hl_isHilbertSchmidt_neg (hp_P_hs hbase D (hsP r' hr') ht)
  have hPs : IsHilbertSchmidt (-P_R D.UR s t) := hl_isHilbertSchmidt_neg (hp_P_hs hbase D hsP' ht)
  obtain ⟨hL, hU⟩ := hsand r' hr'
  have hD : hlJ e (-P_R D.UR r' t - -P_R D.UR s t) =
      hlJ e (-P_R D.UR r' t) - hlJ e (-P_R D.UR s t) := hl_sub hPr hPs e
  rw [hD] at hL hU
  have hTr := hT r' hr' (lt_of_lt_of_le hrδ (min_le_left _ _))
  have hGr' : dist (hlJ e (hp_G D r' t)) (hlJ e (hp_G D s t)) <
      c / (2 * (‖hlJ e (hp_Xop D s t)‖ + 1)) :=
    hG hr' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hrδ (min_le_right _ _))
  rw [dist_eq_norm] at hGr'
  show ‖RieszChaos.m (-P_R D.UR r' t) - RieszChaos.m (-P_R D.UR s t) -
      (r' - s) * ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ‖ ≤ c * ‖r' - s‖
  set g := hlJ e (hp_G D s t) with hg
  set g' := hlJ e (hp_G D r' t) with hg'
  set X := hlJ e (hp_Xop D s t) with hXd
  set Dd := hlJ e (-P_R D.UR r' t) - hlJ e (-P_R D.UR s t) with hDd
  set φr := RieszChaos.m (-P_R D.UR r' t) with hφr
  set φs := RieszChaos.m (-P_R D.UR s t) with hφs
  have hIR : ⟪g, Dd⟫_ℝ - (r' - s) * ⟪g, X⟫_ℝ = ⟪g, Dd - (r' - s) • X⟫_ℝ := by
    simp only [inner_sub_right, real_inner_smul_right]
  have hR1 := abs_le.1 (abs_real_inner_le_norm g (Dd - (r' - s) • X))
  have hG1 : ⟪g', Dd⟫_ℝ - ⟪g, Dd⟫_ℝ = ⟪g' - g, Dd⟫_ℝ := (inner_sub_left _ _ _).symm
  have hG2 := abs_le.1 (abs_real_inner_le_norm (g' - g) Dd)
  have hDdb : ‖Dd‖ ≤ (‖X‖ + 1) * |r' - s| := by
    have h1 : Dd = (r' - s) • X + (Dd - (r' - s) • X) := by abel
    calc ‖Dd‖ = ‖(r' - s) • X + (Dd - (r' - s) • X)‖ := by rw [← h1]
      _ ≤ ‖(r' - s) • X‖ + ‖Dd - (r' - s) • X‖ := norm_add_le _ _
      _ ≤ |r' - s| * ‖X‖ + ε * |r' - s| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (le_of_eq (by ring)) hTr
      _ ≤ (‖X‖ + 1) * |r' - s| := by
          nlinarith [abs_nonneg (r' - s), norm_nonneg X]
  have hkey1 : ‖g' - g‖ * ‖Dd‖ ≤ c / 2 * |r' - s| := by
    have hq : ‖g' - g‖ * (‖X‖ + 1) ≤ c / 2 := by
      have hpos : (0 : ℝ) < 2 * (‖X‖ + 1) := by positivity
      rw [lt_div_iff₀ hpos] at hGr'
      nlinarith
    calc ‖g' - g‖ * ‖Dd‖ ≤ ‖g' - g‖ * ((‖X‖ + 1) * |r' - s|) :=
          mul_le_mul_of_nonneg_left hDdb (norm_nonneg _)
      _ = (‖g' - g‖ * (‖X‖ + 1)) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hkey2 : ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ c / 2 * |r' - s| := by
    have hpos : (0 : ℝ) < 2 * (‖g‖ + 1) := by positivity
    have hq : ε * (‖g‖ + 1) ≤ c / 2 := by
      rw [le_div_iff₀ hpos] at hε2
      nlinarith
    calc ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ ‖g‖ * (ε * |r' - s|) :=
          mul_le_mul_of_nonneg_left hTr (norm_nonneg _)
      _ = (ε * ‖g‖) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          nlinarith [norm_nonneg g]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [abs_nonneg (r' - s)]

/-- The fixed-frame pairing is minus the derivative of `m(A_s)`: `⟪J G_s, J X_s⟫ = -K_s`. -/
theorem bt_pairing_eq (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ =
      -kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
        (regularisedPulledBackKernel α χ R f D.base.Φ s) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  rw [bt_inner_eq hα hbase hχ hR D hs ht e, hl_neg (hp_P_hs hbase D hs ht) e, inner_neg_left]
  congr 1
  obtain ⟨M, _, hM⟩ := rb_regPulled_bound hα hbase hχ hR D.base.Φ
  obtain ⟨C, _, hC⟩ := D.bounded
  unfold kernelPairing
  exact hk_inner e (D.phase_contDiff s hs t ht).continuous.measurable
    (fun z z' => hp_bound_norm (hC s hs t ht z z'))
    (pr_reg_pulled_measurable hbase hχ hR D.base.frame hs)
    (fun z z' => hp_bound_norm (hM s hs z z')) (D.represents_Pkernel s hs t ht)
    (D.regularisedPropagator.represents s hs)

/-- **Trace-log integral identity along the backward path.** For `0 ≤ t` in the time
interval, the kernel pairing is interval integrable on `[0,t]` and its integral is
`m(A_t^R)`. -/
theorem bt_integral (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    IntervalIntegrable (fun s : ℝ => kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (regularisedPulledBackKernel α χ R f D.base.Φ s)) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (regularisedPulledBackKernel α χ R f D.base.Φ s)) = RieszChaos.m (A_t_R D.UR t) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  have hIcc : Icc (0 : ℝ) t ⊆ profileTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hF_cont : ContinuousOn (fun s : ℝ => ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ)
      (Icc 0 t) :=
    (ContinuousOn.inner (hp_G_J_cont hα hbase hχ hR D ht e)
      (hp_Xop_J_cont hα hbase hχ hR D ht e)).mono hIcc
  have hKF : ∀ s ∈ Icc (0 : ℝ) t, kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (regularisedPulledBackKernel α χ R f D.base.Φ s) =
      -⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ := fun s hs => by
    have := bt_pairing_eq hα hbase hχ hR D ht e (hIcc hs)
    linarith
  have hK_cont : ContinuousOn (fun s : ℝ => kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (regularisedPulledBackKernel α χ R f D.base.Φ s)) (Icc 0 t) :=
    (hF_cont.neg).congr hKF
  have hφc : ContinuousOn (fun s => RieszChaos.m (-P_R D.UR s t)) (Icc 0 t) := fun s hs =>
    (bt_deriv hα hbase hχ hR D ht e hs).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt (fun s => RieszChaos.m (-P_R D.UR s t))
      ⟪hlJ e (hp_G D x t), hlJ e (hp_Xop D x t)⟫_ℝ x := fun x hx =>
    (bt_deriv hα hbase hχ hR D ht e (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hFint := hF_cont.intervalIntegrable_of_Icc (μ := volume) ht0
  have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hφc hderiv hFint
  have hKint := hK_cont.intervalIntegrable_of_Icc (μ := volume) ht0
  have hKeq : (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (regularisedPulledBackKernel α χ R f D.base.Φ s)) =
      -∫ s in (0 : ℝ)..t, ⟪hlJ e (hp_G D s t), hlJ e (hp_Xop D s t)⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht0] at hs
    exact hKF s hs
  refine ⟨hKint, ?_⟩
  rw [hKeq, hFT]
  have hPt : P_R D.UR t t = 0 := by
    unfold P_R
    rw [D.regularisedPropagator.identity t ht]
    ext x
    simp
  have hm0 : RieszChaos.m (-P_R D.UR t t) = 0 := by
    rw [hPt, neg_zero, RieszChaos.m_zero]
  show -(RieszChaos.m (-P_R D.UR t t) - RieszChaos.m (-P_R D.UR 0 t)) =
    RieszChaos.m (A_t_R D.UR t)
  rw [hm0]
  unfold A_t_R
  ring

end Spec



end RieszChaos.Proofs
