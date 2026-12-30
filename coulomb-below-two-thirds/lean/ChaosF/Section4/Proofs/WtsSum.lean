module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.WtsKern
public import ChaosF.Section4.Proofs.PrcMeas
public import ChaosF.Section6.Proofs.CoarseLawTransport
public import RepulsiveChaos.Likelihood.TransportProof
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

/-! The centred score work as an ordered sum, and its continuity in time. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos
open scoped ENNReal

variable {N : ℕ}

/-- `A(z)·(K(x - x') - (K*ρ)(x)) + ∫ K(x-y)·J_A(y) dy + M/2` (`A` the velocity field `s`, `M` the mean of the projection);
the last two terms vanish for the score. -/
noncomputable def wts_h (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (u : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (s u z) (K (z.1 - z'.1) - forceMean K f u z.1) + velMean s f K u z.1 + projMeanS s f K u / 2

lemma wts_sum_lt_add (S : Finset (Fin N)) (g : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (g i j + g j i) = ∑ i ∈ S, ∑ j ∈ S.erase i, g i j := by
  have h1 (i : Fin N) : ∑ j ∈ S.erase i, g i j =
      (∑ j ∈ S.filter (fun j => i < j), g i j) + ∑ j ∈ S.filter (fun j => j < i), g i j := by
    rw [← sum_union (by
      rw [disjoint_filter]
      exact fun x _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, ne_eq]
    constructor
    · rintro ⟨h, hj⟩
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr ⟨hj, h⟩
      · exact Or.inl ⟨hj, h⟩
    · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
      · exact ⟨h.ne', hj⟩
      · exact ⟨h.ne, hj⟩
  have h2 : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => j < i), g i j = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), g j i := by
    simp only [sum_filter]
    rw [sum_comm]
  simp only [h1, sum_add_distrib]
  rw [h2]

theorem wts_pairSum {T pad Cf cf Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos} (hf : BaseData T pad Cf cf f)
    (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hK : Measurable K) (hodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    {u : ℝ} (hu : u ∈ paddedWindow T pad) (S : Finset (Fin N)) (Z : Config N) :
    pairSum S (centredS s f K u) Z = ∑ i ∈ S, ∑ j ∈ S.erase i, wts_h s f K u (Z i) (Z j) := by
  have he (z z' : Phase) : centredS s f K u z z' = wts_h s f K u z z' + wts_h s f K u z' z := by
    rw [gen_centred_eq_pieces s f K hodd u z z', gen_projS_eq hf.toDensData hs hu K hK M hKb z,
      gen_projS_eq hf.toDensData hs hu K hK M hKb z']
    unfold pairS wts_h
    rw [show z'.1 - z.1 = -(z.1 - z'.1) by abel, hodd]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right]
    ring
  unfold pairSum
  simp only [he]
  exact wts_sum_lt_add S (fun i j => wts_h s f K u (Z i) (Z j))

/-- The mean field of a bounded continuous kernel is continuous along a continuous path. -/
theorem wts_mean_cont {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {K : Pos → Pos} (hK : Continuous K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ paddedWindow T pad) {x : ℝ → Pos} (hx : ContinuousOn x (Icc a b)) :
    ContinuousOn (fun u => forceMean K f u (x u)) (Icc a b) := by
  have ha : a ∈ paddedWindow T pad := hsub (left_mem_Icc.mpr hab)
  set μ := markLaw f a with hμ
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData a ha).1
  let φ' : ℝ → Phase → Phase := fun u w => φ (projIcc a b hab u) a w
  have hφ' : Continuous fun q : ℝ × Phase => φ' q.1 q.2 := by
    have h1 : Continuous fun q : ℝ × Phase => (((projIcc a b hab q.1 : ℝ)), a, q.2) :=
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk (continuous_const.prodMk continuous_snd)
    exact hφ.joint_continuous.comp_continuous h1 (fun q => ⟨hsub (projIcc a b hab q.1).2, ha, mem_univ _⟩)
  have hx' : Continuous fun u => x (projIcc a b hab u) :=
    hx.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) (fun u => (projIcc a b hab u).2)
  have hc : Continuous fun u => ∫ w, K (x (projIcc a b hab u) - (φ' u w).1) ∂μ := by
    refine continuous_of_dominated (bound := fun _ => M) (fun u => ?_) (fun u => Filter.Eventually.of_forall fun w => hKb _)
      (integrable_const _) (Filter.Eventually.of_forall fun w => ?_)
    · exact (hK.comp (continuous_const.sub (hφ'.comp (continuous_const.prodMk continuous_id)).fst)).aestronglyMeasurable
    · exact hK.comp (hx'.sub (hφ'.comp (continuous_id.prodMk continuous_const)).fst)
  refine hc.continuousOn.congr fun u hu => ?_
  have htr := coarse_reference_transport hf hφ ha (hsub hu)
  have hg : AEStronglyMeasurable (fun w : Phase => K (x u - w.1)) (μ.map (φ u a)) :=
    (hK.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
  unfold forceMean
  rw [← htr.2, ← hμ, integral_map htr.1.measurable.aemeasurable hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [φ', projIcc_of_mem hab hu]

/-- The second term of the projection is continuous along a continuous path. -/
theorem wts_velMean_cont {T pad Cf cf Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos} (hf : BaseData T pad Cf cf f)
    (hs : VelData T pad Cs s) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {K : Pos → Pos} (hK : Continuous K)
    {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ paddedWindow T pad) {x : ℝ → Pos}
    (hx : ContinuousOn x (Icc a b)) :
    ContinuousOn (fun u => velMean s f K u (x u)) (Icc a b) := by
  have hz : ContinuousOn (fun u => ((u, (x u, (0 : Pos))) : ℝ × Phase)) (Icc a b) :=
    continuousOn_id.prodMk (hx.prodMk continuousOn_const)
  have hm : MapsTo (fun u => ((u, (x u, (0 : Pos))) : ℝ × Phase)) (Icc a b) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun u hu => ⟨hsub hu, mem_univ _⟩
  have h1 : ContinuousOn (fun u => s u (x u, (0 : Pos))) (Icc a b) := hs.cont.comp hz hm
  have h2 : ContinuousOn (fun u => projS s f K u (x u, (0 : Pos))) (Icc a b) :=
    (gen_projS_jointCont hf.toDensData hs hK hKb).comp hz hm
  refine ((h1.inner (𝕜 := ℝ) (wts_mean_cont hf hφ hK hKb hab hsub hx)).sub h2).congr fun u hu => ?_
  have h := gen_projS_eq hf.toDensData hs (hsub hu) K hK.measurable M hKb (x u, (0 : Pos))
  simp only [Pi.sub_apply, h]
  ring

/-- Continuity of `wts_h` along two continuous paths. -/
theorem wts_h_cont {T pad Cf cf Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos} (hf : BaseData T pad Cf cf f)
    (hs : VelData T pad Cs s) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {K : Pos → Pos} (hK : Continuous K)
    {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ paddedWindow T pad) {z z' : ℝ → Phase}
    (hz : ContinuousOn z (Icc a b)) (hz' : ContinuousOn z' (Icc a b)) :
    ContinuousOn (fun u => wts_h s f K u (z u) (z' u)) (Icc a b) := by
  unfold wts_h
  refine ((ContinuousOn.inner ?_ (ContinuousOn.sub (hK.comp_continuousOn (hz.fst.sub hz'.fst))
    (wts_mean_cont hf hφ hK hKb hab hsub hz.fst))).add (wts_velMean_cont hf hs hφ hK hKb hab hsub hz.fst)).add
    (((gen_projMeanS_continuousOn hf.toDensData hs hK hKb).mono hsub).div_const 2)
  exact hs.cont.comp (continuousOn_id.prodMk hz) (fun u hu => ⟨hsub hu, mem_univ _⟩)

end ChaosF.Proofs
