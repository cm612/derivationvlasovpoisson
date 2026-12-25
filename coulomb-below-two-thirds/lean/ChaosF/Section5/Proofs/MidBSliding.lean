module
public import ChaosF.Section5.Proofs.MidTransportPair
public import ChaosF.Section5.Proofs.MidEndpointSum

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory RepulsiveChaos

theorem mid_centred_uniform {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (K : Pos→Pos) (M : ℝ) (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M)
    (s : ℝ) (hs : s∈paddedWindow E.T pad) (x y : Phase) :
    ‖centredScore E.f K s x y‖≤8*Cf*M := by
  let μ := markLaw E.f s
  letI : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hE.data.toRepulsive s hs).1
  have hCf := hE.data.C_pos
  have hb (x y : Phase) : ‖pairScore E.f K s x y‖≤2*Cf*M := by
    have h := tp_pairScore_norm_le (f:=E.f) hKb s x y
    have hx := (score_E_bounds hE.data.toRepulsive hs x).1
    have hy := (score_E_bounds hE.data.toRepulsive hs y).1
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right (add_le_add hx hy) hM])
  have ha (x : Phase) : ‖∫ y,pairScore E.f K s x y ∂μ‖≤2*Cf*M :=
    by simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ fun y=>hb x y))
  have ha' (y : Phase) : ‖∫ x,pairScore E.f K s x y ∂μ‖≤2*Cf*M :=
    by simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ fun x=>hb x y))
  have hm : ‖∫ x,∫ y,pairScore E.f K s x y ∂μ ∂μ‖≤2*Cf*M :=
    by simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ ha))
  unfold centredScore centreKernel
  exact (tp_four_norm _ _ _ _).trans (by linarith only [hb x y,ha x,ha' y,hm])

theorem mid_sliding_bound (F : ℝ→ℝ) (s t τ a b B : ℝ) (hst : s≤t) (hτ : 0≤τ)
    (hs : s∈Icc a b) (ht : t+τ∈Icc a b) (hB : 0≤B)
    (hF : ContinuousOn F (Icc a b)) (hbound : ∀ u∈Icc a b,‖F u‖≤B) :
    |(∫ u in t..t+τ,F u)-(∫ u in s..s+τ,F u)|≤2*B*(t-s) := by
  have hI (x y : ℝ) (hx : x∈Icc a b) (hy : y∈Icc a b) : IntervalIntegrable F volume x y :=
    (hF.mono (show uIcc x y⊆Icc a b from Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have ht' : t∈Icc a b := ⟨hs.1.trans hst,by linarith [ht.2]⟩
  have hs' : s+τ∈Icc a b := ⟨by linarith [hs.1],by linarith [ht.2]⟩
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hI s t hs ht') (hI t (t+τ) ht' ht)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hI s (s+τ) hs hs') (hI (s+τ) (t+τ) hs' ht)
  have he : (∫ u in t..t+τ,F u)-(∫ u in s..s+τ,F u)=
      (∫ u in s+τ..t+τ,F u)-(∫ u in s..t,F u) := by linarith only [h₁,h₂]
  rw [he]
  have hb₁ : |∫ u in s..t,F u|≤B*(t-s) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=t) (C:=B) (fun u hu=>hbound u (Set.uIcc_subset_Icc hs ht' (Set.uIoc_subset_uIcc hu))))
  have hb₂ : |∫ u in s+τ..t+τ,F u|≤B*(t-s) := by
    have heq : t+τ-(s+τ)=t-s := by ring
    simpa only [Real.norm_eq_abs,heq,abs_of_nonneg (sub_nonneg.mpr hst)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=s+τ) (b:=t+τ) (C:=B) (fun u hu=>hbound u (Set.uIcc_subset_Icc hs' ht (Set.uIoc_subset_uIcc hu))))
  exact (abs_sub _ _).trans ((add_le_add hb₂ hb₁).trans_eq (by ring))

set_option maxHeartbeats 450000 in
theorem mid_B_sliding_pair {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (hI : I.InTime E.T) (τ : ℝ) (hτ : 0<τ) (hτp : τ≤pad/2)
    (K : Pos→Pos) (hKc : Continuous K) (hKodd : ∀ x,K (-x)= -K x)
    (M : ℝ) (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M)
    (x y : Phase) (s t : ℝ) (hs : s∈Icc I.a I.b) (ht : t∈Icc I.a I.b) (hst : s≤t) :
    |primitiveB E.f E.φ K N τ t (E.φ t I.a x) (E.φ t I.a y)-
      primitiveB E.f E.φ K N τ s (E.φ s I.a x) (E.φ s I.a y)|≤
      charge N/τ*(16*Cf*M)*(t-s) := by
  let F := fun u=>centredScore E.f K u (E.φ u I.a x) (E.φ u I.a y)
  have hwin (u : ℝ) (hu : u∈Icc I.a (I.b+τ)) : u∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,hu.1,hE.data.pad_pos],by linarith [hI.stop,hu.2,hE.data.pad_pos]⟩
  have ha := hwin I.a ⟨le_rfl,by linarith [hI.order]⟩
  have hFc : ContinuousOn F (Icc I.a (I.b+τ)) := (tp_G_continuousOn hE.data.toRepulsive hKc hKodd hKb hM hE.flow ha x y).mono hwin
  have he (u : ℝ) (hu : u∈Icc I.a I.b) : primitiveB E.f E.φ K N τ u (E.φ u I.a x) (E.φ u I.a y)=
      (charge N/τ)*(∫ v in u..u+τ,F v) := by
    unfold primitiveB
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hτ.le]
    have hfun : (∫ v in (0:ℝ)..τ,τ⁻¹*centredScore E.f K (u+v) (E.φ (u+v) u (E.φ u I.a x)) (E.φ (u+v) u (E.φ u I.a y)))=
        ∫ v in (0:ℝ)..τ,τ⁻¹*F (v+u) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hτ.le] at hv
      have hu' := hwin u ⟨hu.1,by linarith [hu.2]⟩
      have huv := hwin (u+v) ⟨by linarith [hu.1,hv.1],by linarith [hu.2,hv.2]⟩
      dsimp only [F]
      rw [hE.flow.comp _ huv _ hu' _ ha,hE.flow.comp _ huv _ hu' _ ha,add_comm u v]
    rw [hfun,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right,zero_add,add_comm τ u]
    ring
  rw [he t ht,he s hs,←mul_sub,abs_mul,abs_of_nonneg (by unfold charge; positivity)]
  have hbound := mid_sliding_bound F s t τ I.a (I.b+τ) (8*Cf*M) hst hτ.le
    ⟨hs.1,by linarith [hs.2]⟩ ⟨by linarith [ht.1],by linarith [ht.2]⟩
    (by positivity [hE.data.C_pos]) hFc (fun u hu=>mid_centred_uniform hE K M hM hKb u (hwin u hu) _ _)
  exact (mul_le_mul_of_nonneg_left hbound (by unfold charge; positivity)).trans_eq (by ring)

end ChaosF.Proofs
