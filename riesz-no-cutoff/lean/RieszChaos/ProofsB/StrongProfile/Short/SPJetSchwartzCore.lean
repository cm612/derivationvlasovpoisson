module

public import RieszChaos.ProofsB.StrongProfile.Jet.FlowJet
public import RieszChaos.ProofsB.StrongProfile.Short.SPFirstOrder
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Bornology.Constructions

/-!
# Conditional all-order Schwartz regularity via jet flows

The jet calculus of `RepulsiveChaos.Final.Example.FlowJet` (Part D, used with
reference) gives all-order phase regularity of the characteristic flow once
the spatial field `E` has bounded derivatives of all orders.  Composing the
flow jet with the Gaussian datum, whose derivatives decay faster than any
polynomial (see `SPDatumDecay.lean`), yields the short-interval
`UniformSchwartz` property of `spTransDens E`.

The only analytic input left open is that the fixed field `E` itself has
bounded derivatives of all orders (`hEjet` below): this is the convolution
bootstrap `E = K_α * ρ` from regularity of the transported density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-! ## The Japanese-bracket polynomial weights are slow -/

/-- The polynomial weight `⟨z⟩^{-q}` on phase space. -/
noncomputable def spJBWeight (q : ℝ) (z : Phase) : ℝ := japaneseBracket z ^ (-q)

lemma spJBWeight_nonneg (q : ℝ) (z : Phase) : 0 ≤ spJBWeight q z :=
  Real.rpow_nonneg (japaneseBracket_pos z).le _

lemma phaseNorm_le_two_norm (w : Phase) : phaseNorm w ≤ 2 * ‖w‖ := by
  have ha := norm_nonneg w.1
  have hb := norm_nonneg w.2
  have hm : ‖w‖ = max ‖w.1‖ ‖w.2‖ := Prod.norm_def w
  have hsq : phaseNormSq w = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := rfl
  have hpn : phaseNorm w = Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    unfold phaseNorm; rw [hsq]
  rw [hpn, hm]
  have hmax0 : 0 ≤ max ‖w.1‖ ‖w.2‖ := le_trans ha (le_max_left _ _)
  have hsqle : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ (2 * max ‖w.1‖ ‖w.2‖) ^ 2 := by
    have h1 : ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_left _ _
    have h2 : ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_right _ _
    nlinarith
  calc Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
      ≤ Real.sqrt ((2 * max ‖w.1‖ ‖w.2‖) ^ 2) := Real.sqrt_le_sqrt hsqle
    _ = 2 * max ‖w.1‖ ‖w.2‖ := Real.sqrt_sq (by positivity)

lemma norm_le_phaseNorm (w : Phase) : ‖w‖ ≤ phaseNorm w := by
  have ha := norm_nonneg w.1
  have hb := norm_nonneg w.2
  have hm : ‖w‖ = max ‖w.1‖ ‖w.2‖ := Prod.norm_def w
  have hpn : phaseNorm w = Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    unfold phaseNorm; rw [phaseNormSq_def]
  rw [hm, hpn]
  have hmax0 : 0 ≤ max ‖w.1‖ ‖w.2‖ := le_trans ha (le_max_left _ _)
  have hmax_sq : max ‖w.1‖ ‖w.2‖ = Real.sqrt ((max ‖w.1‖ ‖w.2‖) ^ 2) :=
    (Real.sqrt_sq hmax0).symm
  rw [hmax_sq]
  apply Real.sqrt_le_sqrt
  rcases le_total ‖w.1‖ ‖w.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg ‖w.1‖]
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖w.2‖]

lemma phaseNorm_add_le (a b : Phase) : phaseNorm (a + b) ≤ phaseNorm a + phaseNorm b := by
  let A1 := ‖a.1‖
  let A2 := ‖a.2‖
  let B1 := ‖b.1‖
  let B2 := ‖b.2‖
  let r := phaseNorm a
  let s := phaseNorm b
  have hA1 : 0 ≤ A1 := norm_nonneg _
  have hA2 : 0 ≤ A2 := norm_nonneg _
  have hB1 : 0 ≤ B1 := norm_nonneg _
  have hB2 : 0 ≤ B2 := norm_nonneg _
  have hr : r = Real.sqrt (A1 ^ 2 + A2 ^ 2) := by
    simp only [r, phaseNorm, phaseNormSq_def, A1, A2]
  have hs : s = Real.sqrt (B1 ^ 2 + B2 ^ 2) := by
    simp only [s, phaseNorm, phaseNormSq_def, B1, B2]
  have hr0 : 0 ≤ r := phaseNorm_nonneg a
  have hs0 : 0 ≤ s := phaseNorm_nonneg b
  have hcs_sq : (A1 * B1 + A2 * B2) ^ 2 ≤ (A1 ^ 2 + A2 ^ 2) * (B1 ^ 2 + B2 ^ 2) := by
    nlinarith [sq_nonneg (A1 * B2 - A2 * B1)]
  have hcs_prod_sq : (A1 * B1 + A2 * B2) ^ 2 ≤ (r * s) ^ 2 := by
    rw [hr, hs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact hcs_sq
  have hcs_abs : |A1 * B1 + A2 * B2| ≤ r * s := by
    have h1 := Real.sqrt_le_sqrt hcs_prod_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hcs : A1 * B1 + A2 * B2 ≤ r * s := (le_abs_self _).trans hcs_abs
  have hQ : phaseNormSq (a + b) ≤ (r + s) ^ 2 := by
    have h1 : ‖a.1 + b.1‖ ^ 2 ≤ (A1 + B1) ^ 2 := by
      have h := norm_add_le a.1 b.1
      nlinarith [norm_nonneg (a.1 + b.1)]
    have h2 : ‖a.2 + b.2‖ ^ 2 ≤ (A2 + B2) ^ 2 := by
      have h := norm_add_le a.2 b.2
      nlinarith [norm_nonneg (a.2 + b.2)]
    have hAeq : A1 ^ 2 + A2 ^ 2 = r ^ 2 := by
      rw [hr, Real.sq_sqrt (by positivity)]
    have hBeq : B1 ^ 2 + B2 ^ 2 = s ^ 2 := by
      rw [hs, Real.sq_sqrt (by positivity)]
    have : phaseNormSq (a + b) = ‖a.1 + b.1‖ ^ 2 + ‖a.2 + b.2‖ ^ 2 := rfl
    rw [this]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hQ
  have hss : Real.sqrt ((r + s) ^ 2) = r + s :=
    Real.sqrt_sq (by linarith [hr0, hs0])
  have hsqrt' : Real.sqrt (phaseNormSq (a + b)) ≤ r + s := by
    rwa [hss] at hsqrt
  have hphase : phaseNorm (a + b) = Real.sqrt (phaseNormSq (a + b)) := rfl
  rw [hphase]
  simpa [r, s] using hsqrt'

lemma abs_japaneseBracket_sub_le_phaseDist (z z' : Phase) :
    |japaneseBracket z - japaneseBracket z'| ≤ phaseDist z z' := by
  -- `jb(z) = sqrt(1 + r^2)` with `r = phaseNorm z`
  have hdist : phaseNorm z ≤ phaseDist z z' + phaseNorm z' := by
    have h := phaseNorm_add_le (z - z') z'
    have e : (z - z') + z' = z := by abel
    rw [e] at h
    simpa [phaseDist] using h
  have hd0 : 0 ≤ phaseDist z z' := phaseDist_nonneg z z'
  have hz'0 : 0 ≤ phaseNorm z' := phaseNorm_nonneg z'
  -- `sqrt(1+(a+b)^2) ≤ sqrt(1+a^2)+b` for `a,b ≥ 0`
  have hstep : japaneseBracket z ≤ japaneseBracket z' + phaseDist z z' := by
    have hf : Real.sqrt (1 + phaseNorm z ^ 2) ≤
        Real.sqrt (1 + phaseNorm z' ^ 2) + phaseDist z z' := by
      have hsq : 1 + phaseNorm z ^ 2 ≤
          (Real.sqrt (1 + phaseNorm z' ^ 2) + phaseDist z z') ^ 2 := by
        have hrle : phaseNorm z ^ 2 ≤ (phaseDist z z' + phaseNorm z') ^ 2 := by
          have hnn : 0 ≤ phaseNorm z := phaseNorm_nonneg z
          nlinarith
        have hsq_r' : (Real.sqrt (1 + phaseNorm z' ^ 2)) ^ 2 = 1 + phaseNorm z' ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hcross : phaseNorm z' ≤ Real.sqrt (1 + phaseNorm z' ^ 2) := by
          have hsq' : phaseNorm z' ^ 2 ≤ 1 + phaseNorm z' ^ 2 := by nlinarith
          calc phaseNorm z' = Real.sqrt (phaseNorm z' ^ 2) := (Real.sqrt_sq hz'0).symm
            _ ≤ Real.sqrt (1 + phaseNorm z' ^ 2) := Real.sqrt_le_sqrt hsq'
        have hsqr0 : 0 ≤ Real.sqrt (1 + phaseNorm z' ^ 2) := Real.sqrt_nonneg _
        nlinarith [sq_nonneg (phaseDist z z')]
      calc Real.sqrt (1 + phaseNorm z ^ 2)
          ≤ Real.sqrt ((Real.sqrt (1 + phaseNorm z' ^ 2) + phaseDist z z') ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (1 + phaseNorm z' ^ 2) + phaseDist z z' :=
            Real.sqrt_sq (by positivity)
    calc japaneseBracket z = Real.sqrt (1 + phaseNorm z ^ 2) := by
          unfold japaneseBracket
          rw [phaseNorm_sq]
      _ ≤ Real.sqrt (1 + phaseNorm z' ^ 2) + phaseDist z z' := hf
      _ = japaneseBracket z' + phaseDist z z' := by
          unfold japaneseBracket; rw [phaseNorm_sq]
  have hstep2 : japaneseBracket z' ≤ japaneseBracket z + phaseDist z z' := by
    have h := phaseNorm_add_le (z' - z) z
    have e : (z' - z) + z = z' := by abel
    rw [e] at h
    have hpd : phaseNorm (z' - z) = phaseDist z z' := by
      simp [phaseDist, phaseNorm, phaseNormSq, norm_sub_rev]
    have hdist' : phaseNorm z' ≤ phaseDist z z' + phaseNorm z := by
      simpa [hpd] using h
    have hf : Real.sqrt (1 + phaseNorm z' ^ 2) ≤
        Real.sqrt (1 + phaseNorm z ^ 2) + phaseDist z z' := by
      have hsq : 1 + phaseNorm z' ^ 2 ≤
          (Real.sqrt (1 + phaseNorm z ^ 2) + phaseDist z z') ^ 2 := by
        have hrle : phaseNorm z' ^ 2 ≤ (phaseDist z z' + phaseNorm z) ^ 2 := by
          have hnn : 0 ≤ phaseNorm z' := phaseNorm_nonneg z'
          nlinarith
        have hsq_r : (Real.sqrt (1 + phaseNorm z ^ 2)) ^ 2 = 1 + phaseNorm z ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hcross : phaseNorm z ≤ Real.sqrt (1 + phaseNorm z ^ 2) := by
          have hsq' : phaseNorm z ^ 2 ≤ 1 + phaseNorm z ^ 2 := by nlinarith
          calc phaseNorm z = Real.sqrt (phaseNorm z ^ 2) := (Real.sqrt_sq (phaseNorm_nonneg z)).symm
            _ ≤ Real.sqrt (1 + phaseNorm z ^ 2) := Real.sqrt_le_sqrt hsq'
        have hsqr0 : 0 ≤ Real.sqrt (1 + phaseNorm z ^ 2) := Real.sqrt_nonneg _
        nlinarith [sq_nonneg (phaseDist z z')]
      calc Real.sqrt (1 + phaseNorm z' ^ 2)
          ≤ Real.sqrt ((Real.sqrt (1 + phaseNorm z ^ 2) + phaseDist z z') ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (1 + phaseNorm z ^ 2) + phaseDist z z' :=
            Real.sqrt_sq (by positivity)
    calc japaneseBracket z' = Real.sqrt (1 + phaseNorm z' ^ 2) := by
          unfold japaneseBracket; rw [phaseNorm_sq]
      _ ≤ Real.sqrt (1 + phaseNorm z ^ 2) + phaseDist z z' := hf
      _ = japaneseBracket z + phaseDist z z' := by
          unfold japaneseBracket; rw [phaseNorm_sq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma spJBWeight_slow {q : ℝ} (hq : 0 ≤ q) : SlowW (spJBWeight q) := by
  refine ⟨spJBWeight_nonneg q, ?_⟩
  let A : ℝ := (6 : ℝ) ^ q
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  refine ⟨A, fun y y' hy => ?_⟩
  have hdist : phaseDist y y' ≤ 2 := by
    have h := phaseNorm_le_two_norm (y - y')
    rw [phaseDist]
    nlinarith [norm_nonneg (y - y')]
  have hlip := abs_japaneseBracket_sub_le_phaseDist y y'
  have hjb_y'le : japaneseBracket y' ≤ japaneseBracket y + 2 := by
    have := (abs_le.mp hlip).1
    linarith
  have hjb_yle : japaneseBracket y ≤ japaneseBracket y' + 2 := by
    have := (abs_le.mp hlip).2
    linarith
  have hposy : 0 < japaneseBracket y := japaneseBracket_pos y
  have hposy' : 0 < japaneseBracket y' := japaneseBracket_pos y'
  by_cases hbig : 4 ≤ japaneseBracket y
  · have hhalf : japaneseBracket y / 2 ≤ japaneseBracket y' := by linarith
    have hposhalf : 0 < japaneseBracket y / 2 := by positivity
    have hq' : japaneseBracket y' ^ (-q) ≤ (japaneseBracket y / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hposhalf hhalf (by linarith : -q ≤ 0)
    have h2 : (japaneseBracket y / 2) ^ (-q) =
        (2 : ℝ) ^ q * japaneseBracket y ^ (-q) := by
      have hdiv : japaneseBracket y / 2 = (2 : ℝ) ^ (-1 : ℝ) * japaneseBracket y := by
        rw [Real.rpow_neg_one]; field_simp
      rw [hdiv, Real.mul_rpow (by norm_num) hposy.le]
      have h2q : ((2 : ℝ) ^ (-1 : ℝ)) ^ (-q) = (2 : ℝ) ^ q := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : (-1 : ℝ) * (-q) = q := by ring
        rw [hexp]
      rw [h2q]
    have hA2 : (2 : ℝ) ^ q ≤ A :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hq
    calc spJBWeight q y' ≤ (japaneseBracket y / 2) ^ (-q) := hq'
      _ = (2 : ℝ) ^ q * japaneseBracket y ^ (-q) := h2
      _ ≤ A * japaneseBracket y ^ (-q) := by
          exact mul_le_mul_of_nonneg_right hA2 (Real.rpow_nonneg hposy.le _)
      _ = A * spJBWeight q y := rfl
  · have hsmall : japaneseBracket y < 4 := lt_of_not_ge hbig
    have hle6 : japaneseBracket y' ≤ 6 := by linarith
    have hle6y : japaneseBracket y ≤ 6 := by linarith
    have h1 : japaneseBracket y' ^ (-q) ≤ 1 := by
      have hbase : 1 ≤ japaneseBracket y' := one_le_japaneseBracket y'
      simpa using Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith : -q ≤ 0)
    have h6 : (6 : ℝ) ^ (-q) ≤ japaneseBracket y ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hposy hle6y (by linarith : -q ≤ 0)
    have hprod : (1 : ℝ) ≤ A * japaneseBracket y ^ (-q) := by
      have hApos : 0 < A := Real.rpow_pos_of_pos (by norm_num) q
      have hm := mul_le_mul_of_nonneg_left h6 hApos.le
      have heq : A * (6 : ℝ) ^ (-q) = 1 := by
        simp only [A]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]
        ring_nf
        simp
      rwa [heq] at hm
    calc spJBWeight q y' = japaneseBracket y' ^ (-q) := rfl
      _ ≤ 1 := h1
      _ ≤ A * japaneseBracket y ^ (-q) := hprod
      _ = A * spJBWeight q y := rfl

/-! ## Jets of the Vlasov field and of the characteristic flow -/

lemma spVF_jet {E : ℝ → Pos → Pos} {m : ℕ} (hm : 1 ≤ m)
    (hE : JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)) :
    JetH unitW 0 m Phase (fun t : ℝ => fun z : Phase => spVF E t z) := by
  let fstL : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  let sndL : Phase →L[ℝ] Pos := ContinuousLinearMap.snd ℝ Pos Pos
  let vpartL : Phase →L[ℝ] Phase := sndL.prod (0 : Phase →L[ℝ] Pos)
  let inrL : Pos →L[ℝ] Phase := ContinuousLinearMap.inr ℝ Pos Pos
  have hlin : JetH unitW 0 m Phase (fun _ : ℝ => fun z : Phase => vpartL z) :=
    jet_linear (ι := ℝ) (V := Phase) (W := Phase) (β := 0) le_rfl (m := m) hm vpartL
  have hpre : JetH unitW 0 m Pos (fun t : ℝ => fun z : Phase => E t (fstL z + 0)) :=
    jet_precomp_affine (ι := ℝ) (V := Pos) (V' := Phase) (W := Pos) le_rfl m fstL 0 hE
  have hpre' : JetH unitW 0 m Pos (fun t : ℝ => fun z : Phase => E t z.1) := by
    simpa [fstL] using hpre
  have hpost : JetH unitW 0 m Phase (fun t : ℝ => fun z : Phase => inrL (E t z.1)) :=
    jet_postcomp (ι := ℝ) (V := Phase) (W := Pos) (W' := Phase) m inrL hpre'
  have hsum := jet_add (ι := ℝ) (V := Phase) (W := Phase) m hlin hpost
  have hfun : (fun t : ℝ => fun z : Phase => vpartL z + inrL (E t z.1)) =
      fun t : ℝ => fun z : Phase => spVF E t z := by
    funext t z
    ext
    · simp [vpartL, sndL, inrL]
    · simp [vpartL, sndL, inrL]
  rwa [hfun] at hsum

/-- Uniform Lipschitz bound in the initial phase point on `[0, τ]`. -/
lemma sp_flow_lipschitz_initial {E : ℝ → Pos → Pos} {L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (_hτ0 : 0 ≤ τ) :
    ∃ Lφ : ℝ, 0 ≤ Lφ ∧ ∀ t ∈ Set.Icc 0 τ, ∀ z z' : Phase,
      ‖spFlow E 0 t z - spFlow E 0 t z'‖ ≤ Lφ * ‖z - z'‖ := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  let Lφ : ℝ := Real.exp ((max 1 L) * τ)
  have hLφ0 : 0 ≤ Lφ := (Real.exp_pos _).le
  refine ⟨Lφ, hLφ0, fun t ht z z' => ?_⟩
  have h := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hφ 0 t z z'
  have hexp : (Real.toNNReal (max 1 L) : ℝ) * |(0 : ℝ) - t| ≤ (max 1 L) * τ := by
    rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 L))]
    have habs : |(0 : ℝ) - t| = t := by rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
    rw [habs]
    exact mul_le_mul_of_nonneg_left ht.2 (le_trans zero_le_one (le_max_left 1 L))
  calc ‖spFlow E 0 t z - spFlow E 0 t z'‖
      ≤ Real.exp ((Real.toNNReal (max 1 L) : ℝ) * |(0 : ℝ) - t|) * ‖z - z'‖ := h
    _ ≤ Real.exp ((max 1 L) * τ) * ‖z - z'‖ := by
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (norm_nonneg _)
    _ = Lφ * ‖z - z'‖ := rfl

/-- `spDatum` is smooth of every finite order. -/
lemma spDatum_contDiff_nat (m : ℕ) : ContDiff ℝ (m : ℕ∞ω) spDatum := by
  have hraw : ContDiff ℝ (∞ : ℕ∞ω) spDatum := by
    unfold spDatum
    exact contDiff_const.mul spRaw_contDiff
  exact hraw.of_le (by simp)

/-- Any polynomial power of the Japanese bracket times a Gaussian is bounded. -/
lemma japaneseBracket_pow_mul_exp_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      japaneseBracket z ^ k * Real.exp (-c * phaseNormSq z) ≤ C := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (k : ℝ) / 2 ≤ (M : ℝ) :=
    ⟨Nat.ceil ((k : ℝ) / 2), Nat.le_ceil _⟩
  obtain ⟨C1, hC10, hC1⟩ := exists_pow_mul_exp_neg_le M hc
  refine ⟨C1, hC10, fun z => ?_⟩
  have hQ0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
  have hbase : 1 ≤ 1 + phaseNormSq z := by linarith
  have hpos : 0 < 1 + phaseNormSq z := by linarith
  have hjb : japaneseBracket z ^ k = (1 + phaseNormSq z) ^ ((k : ℝ) / 2) := by
    rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1
    ring
  have hpow : (1 + phaseNormSq z) ^ ((k : ℝ) / 2) ≤ (1 + phaseNormSq z) ^ (M : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hM
  have hnat : (1 + phaseNormSq z) ^ (M : ℝ) = (1 + phaseNormSq z) ^ M :=
    Real.rpow_natCast _ M
  calc japaneseBracket z ^ k * Real.exp (-c * phaseNormSq z)
      = (1 + phaseNormSq z) ^ ((k : ℝ) / 2) * Real.exp (-c * phaseNormSq z) := by rw [hjb]
    _ ≤ (1 + phaseNormSq z) ^ (M : ℝ) * Real.exp (-c * phaseNormSq z) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (1 + phaseNormSq z) ^ M * Real.exp (-c * phaseNormSq z) := by rw [hnat]
    _ ≤ C1 := hC1 (phaseNormSq z) hQ0


end RieszChaos.I1
