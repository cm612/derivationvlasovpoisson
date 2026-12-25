module

public import ChaosF.Final.Proofs.ThbQ

/-! # Thermal part, B5 (3): the time derivative of the centred sum along the particle flow.

`thb_B_deriv_proof` is the statement of `thb_B_deriv` (ThbSkel.lean, B5).  Proof: the centred pair kernel at time `s`
is `V(z.1 - z'.1) - (mean of V(z.1 - .)) - (mean of V(. - z'.1)) + (double mean)`, and each of the four pieces
is differentiated along the particle flow by P2 (`thb_P2`, the means) and P3 (`thb_P3`, the double mean).  The
derivatives combine, by the symmetry of the force kernel `thb_vK`, into minus the centred kernel of `thb_vK` at time `t`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ContDiff

/-- The Newton flow of a good datum is differentiable with the particle field as derivative (copy of `smc_flow_hasDeriv`). -/
lemma thb_flow_hasDeriv {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (t : ℝ) :
    HasDerivAt (fun u => particleFlow ζ β u Z)
      (CoulombCutoff.particleField (coreForce ζ (coreRadius β N)) (particleFlow ζ β t Z)) t := by
  obtain ⟨-, -, hd⟩ := Classical.choose_spec hZ
  have hfl : ∀ t, particleFlow ζ β t Z = Classical.choose hZ t := fun t => by
    unfold particleFlow
    rw [dif_pos hZ]
  have hfun : (fun u => particleFlow ζ β u Z) = Classical.choose hZ := funext hfl
  rw [hfun, hfl t]
  exact hd t

/-- Position and velocity of one particle along the flow (copy of `smc_comp_deriv`). -/
lemma thb_comp_deriv {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun u => (particleFlow ζ β u Z i).1) (particleFlow ζ β t Z i).2 t ∧
    HasDerivAt (fun u => (particleFlow ζ β u Z i).2)
      (CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β t Z) i) t := by
  have h : HasDerivAt (fun u => particleFlow ζ β u Z i)
      ((particleFlow ζ β t Z i).2, CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β t Z) i) t :=
    (hasDerivAt_pi.1 (thb_flow_hasDeriv ζ β Z hZ t)) i
  have c1 := hasFDerivAt_fst.comp_hasDerivAt t h
  have c2 := hasFDerivAt_snd.comp_hasDerivAt t h
  exact ⟨c1, c2⟩

/-- The pairing `W(z,z') = <v - v', K_eps(x - x')>` of the centred kernel of B5. -/
noncomputable def thb_vK (ζ : ℝ → ℝ) (ε : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (z.2 - z'.2) (coreForce ζ ε (z.1 - z'.1))

lemma thb_vK_symm (ζ : ℝ → ℝ) (ε : ℝ) (z z' : Phase) : thb_vK ζ ε z z' = thb_vK ζ ε z' z := by
  unfold thb_vK
  rw [← neg_sub z.1 z'.1, ← neg_sub z.2 z'.2, thb_coreForce_neg, inner_neg_neg]

lemma thb_vK_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (fun p : Phase × Phase => thb_vK ζ ε p.1 p.2) ((markLaw f t).prod (markLaw f t)) := by
  haveI := thb_markLaw_prob hf ht
  have hcont : Continuous (fun p : Phase × Phase => thb_vK ζ ε p.1 p.2) := by
    unfold thb_vK
    refine Continuous.inner ?_ ?_
    · fun_prop
    · exact (thb_coreForce_continuous hζ hε).comp (by fun_prop)
  have hv := thb_vel_integrable hf ht
  have hb : Integrable (fun p : Phase × Phase => (2 * (ε⁻¹ * ε⁻¹)) * (‖p.1.2‖ + ‖p.2.2‖))
      ((markLaw f t).prod (markLaw f t)) :=
    ((hv.comp_fst (markLaw f t)).add (hv.comp_snd (markLaw f t))).const_mul _
  refine Integrable.mono' hb hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  unfold thb_vK
  have hK : ‖coreForce ζ ε (p.1.1 - p.2.1)‖ ≤ 2 * (ε⁻¹ * ε⁻¹) := thb_coreForce_le hζ hε _
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (p.1.2 - p.2.2) (coreForce ζ ε (p.1.1 - p.2.1))
  have h2 := norm_sub_le p.1.2 p.2.2
  calc ‖inner ℝ (p.1.2 - p.2.2) (coreForce ζ ε (p.1.1 - p.2.1))‖
      ≤ ‖p.1.2 - p.2.2‖ * ‖coreForce ζ ε (p.1.1 - p.2.1)‖ := h1
    _ ≤ (‖p.1.2‖ + ‖p.2.2‖) * (2 * (ε⁻¹ * ε⁻¹)) :=
        mul_le_mul h2 hK (norm_nonneg _) (by positivity)
    _ = (2 * (ε⁻¹ * ε⁻¹)) * (‖p.1.2‖ + ‖p.2.2‖) := mul_comm _ _

/-- The derivative of the centred pair kernel `thb_cen` of one pair of particles along the flow. -/
theorem thb_pair_deriv {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} {N : ℕ} (Z : Config N) (hZ : Z ∈ goodInitial ζ β) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (i j : Fin N) :
    HasDerivAt (fun s => thb_cen ζ (coreRadius β N) f s (particleFlow ζ β s Z i) (particleFlow ζ β s Z j))
      (-(centreKernel (markLaw f t) (thb_vK ζ (coreRadius β N)) (particleFlow ζ β t Z i)
        (particleFlow ζ β t Z j))) t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Fin.pos i)
  set ε : ℝ := coreRadius β N with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hNpos _
  obtain ⟨φ, hφ, hmpT⟩ := ChaosF.Thd.thd_fl_referenceFlow (ChaosF.Thd.FlowData.of_base hf)
  have hT : ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad,
      (markLaw f t).map (φ s t) = markLaw f s := fun s hs t ht => (hmpT s hs t ht).2
  have hmp : ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad,
      MeasurePreserving (φ s t) volume volume := fun s hs t ht => (hmpT s hs t ht).1
  have hx : ∀ k : Fin N, ∀ s, HasDerivAt (fun u => (particleFlow ζ β u Z k).1)
      (particleFlow ζ β s Z k).2 s := fun k s => (thb_comp_deriv ζ β Z hZ k s).1
  have hw : ∀ k : Fin N, ContinuousAt (fun u => (particleFlow ζ β u Z k).2) t := fun k =>
    (thb_comp_deriv ζ β Z hZ k t).2.continuousAt
  have hA1 : HasDerivAt (fun s => thb_pair ζ ε (particleFlow ζ β s Z i) (particleFlow ζ β s Z j))
      (inner ℝ (-(coreForce ζ ε ((particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1)))
        ((particleFlow ζ β t Z i).2 - (particleFlow ζ β t Z j).2)) t := by
    have hp : HasDerivAt (fun s => (particleFlow ζ β s Z i).1 - (particleFlow ζ β s Z j).1)
        ((particleFlow ζ β t Z i).2 - (particleFlow ζ β t Z j).2) t := (hx i t).sub (hx j t)
    exact (thb_V_hasFDerivAt_all hζ hε _).comp_hasDerivAt t hp
  have hA2 : HasDerivAt (fun s => ∫ a, thb_pair ζ ε a (particleFlow ζ β s Z j) ∂(markLaw f s))
      (∫ y, inner ℝ (-(coreForce ζ ε ((particleFlow ζ β t Z j).1 - y.1)))
        ((particleFlow ζ β t Z j).2 - y.2) ∂(markLaw f t)) t := by
    have h := thb_P2 hf hφ hT hmp hζ hε ht (fun s => (particleFlow ζ β s Z j).1)
      (fun s => (particleFlow ζ β s Z j).2) (hx j) (hw j)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show ∫ a, thb_V ζ ε (a.1 - (particleFlow ζ β s Z j).1) ∂(markLaw f s) = _
    congr 1
    funext a
    exact thb_V_comm ζ ε a.1 _
  have hA3 : HasDerivAt (fun s => ∫ a, thb_pair ζ ε (particleFlow ζ β s Z i) a ∂(markLaw f s))
      (∫ y, inner ℝ (-(coreForce ζ ε ((particleFlow ζ β t Z i).1 - y.1)))
        ((particleFlow ζ β t Z i).2 - y.2) ∂(markLaw f t)) t :=
    thb_P2 hf hφ hT hmp hζ hε ht (fun s => (particleFlow ζ β s Z i).1)
      (fun s => (particleFlow ζ β s Z i).2) (hx i) (hw i)
  have hA4 := thb_P3 hf hφ hT hmp hζ hε ht
  have hG := ((hA1.sub hA3).sub hA2).add hA4
  refine hG.congr_deriv ?_
  -- the algebra of the four derivatives
  set μ := markLaw f t with hμ
  haveI := thb_markLaw_prob hf.toDensData ht
  set z := particleFlow ζ β t Z i with hz
  set z' := particleFlow ζ β t Z j with hz'
  have eD1 : inner ℝ (-(coreForce ζ ε (z.1 - z'.1))) (z.2 - z'.2) = -thb_vK ζ ε z z' := by
    unfold thb_vK
    rw [inner_neg_left, real_inner_comm]
  have eD2 : (∫ y, inner ℝ (-(coreForce ζ ε (z'.1 - y.1))) (z'.2 - y.2) ∂μ) =
      -∫ y, thb_vK ζ ε z' y ∂μ := by
    rw [← integral_neg]
    congr 1
    funext y
    unfold thb_vK
    rw [inner_neg_left, real_inner_comm]
  have eD3 : (∫ y, inner ℝ (-(coreForce ζ ε (z.1 - y.1))) (z.2 - y.2) ∂μ) =
      -∫ y, thb_vK ζ ε z y ∂μ := by
    rw [← integral_neg]
    congr 1
    funext y
    unfold thb_vK
    rw [inner_neg_left, real_inner_comm]
  have eD4 : (∫ p : Phase × Phase, inner ℝ (-(coreForce ζ ε (p.1.1 - p.2.1))) (p.1.2 - p.2.2) ∂(μ.prod μ)) =
      -∫ a, ∫ b, thb_vK ζ ε a b ∂μ ∂μ := by
    have hI := thb_vK_integrable hf.toDensData hζ hε ht
    have hprodI : (∫ a, ∫ b, thb_vK ζ ε a b ∂μ ∂μ) = ∫ p : Phase × Phase, thb_vK ζ ε p.1 p.2 ∂(μ.prod μ) :=
      (integral_prod (fun p : Phase × Phase => thb_vK ζ ε p.1 p.2) hI).symm
    rw [hprodI, ← integral_neg]
    congr 1
    funext p
    unfold thb_vK
    rw [inner_neg_left, real_inner_comm]
  have esym : (∫ y, thb_vK ζ ε y z' ∂μ) = ∫ y, thb_vK ζ ε z' y ∂μ := by
    congr 1
    funext y
    exact thb_vK_symm ζ ε y z'
  unfold centreKernel
  rw [eD1, eD2, eD3, eD4, esym]
  ring

/-- **B5** (`thb_B_deriv`): on `goodInitial`, the centred sum `B_t^N(Z_t)` has derivative
`-q sum_{i<j} ((v-v') . K_eps(x-x'))°(Z_i(t), Z_j(t))`. -/
theorem thb_B_deriv_proof {N : ℕ} {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} (Z : Config N) (hZ : Z ∈ goodInitial ζ β) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    HasDerivAt (fun s => thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z))
      (-(charge N) * pairSum Finset.univ
        (centreKernel (markLaw f t) (fun z z' => inner ℝ (z.2 - z'.2) (coreForce ζ (coreRadius β N) (z.1 - z'.1))))
        (particleFlow ζ β t Z)) t := by
  unfold thb_B pairSum
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
    (A := fun i s => ∑ j ∈ Finset.univ.filter (fun j => i < j),
      thb_cen ζ (coreRadius β N) f s (particleFlow ζ β s Z i) (particleFlow ζ β s Z j))
    (A' := fun i => ∑ j ∈ Finset.univ.filter (fun j => i < j),
      -(centreKernel (markLaw f t) (thb_vK ζ (coreRadius β N)) (particleFlow ζ β t Z i)
        (particleFlow ζ β t Z j)))
    (fun i _ => HasDerivAt.fun_sum (u := Finset.univ.filter (fun j => i < j))
      (fun j _ => thb_pair_deriv hf hζ Z hZ ht i j))
  have h2 := hsum.const_mul (charge N)
  convert h2 using 1
  simp only [Finset.mul_sum, neg_mul, mul_neg]
  try rfl
