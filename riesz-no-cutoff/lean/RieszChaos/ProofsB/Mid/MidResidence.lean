module

public import RieszChaos.ProofsB.Mid.MidVariation

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- On a sufficiently short horizon, two active visits to a spatial
ball at speed ≥ν occur within O(r/ν) of each other. The spatial
Lipschitz force bound, not a bound on absolute velocities or L/ν,
controls this duration. -/
theorem mid_active_residence {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ r ν : ℝ,0<r→0<ν→
      let E := {u : ℝ|u∈Icc 0 L ∧ ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤r ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖}
      volume E≤ENNReal.ofReal (10*r/ν) := by
  obtain ⟨M,hM,hLip⟩ := mid_flow_lip hbase hframe
  obtain ⟨K,hK,hfield⟩ := hbase.field_boundedLipschitz.lipschitz
  let D := K*M
  have hD : 0≤D := mul_nonneg hK hM
  let L₀ := min 1 (1/(2*(1+D)))
  have hL₀ : 0<L₀ := by unfold L₀; positivity
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ hsL z z' r ν hr hν E
  have hL1 : L≤1 := hLL₀.trans (min_le_left _ _)
  have hLD : D*L≤1/2 := by
    have hl := hLL₀.trans (min_le_right _ _)
    have H := (le_div_iff₀ (show 0<2*(1+D) by positivity)).mp hl
    nlinarith
  let Y (u : ℝ) := (Φ (s+u) s z).1-(Φ (s+u) s z').1
  let W (u : ℝ) := (Φ (s+u) s z).2-(Φ (s+u) s z').2
  have hwin (u : ℝ) (hu : u∈Icc 0 L) : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hu.2]⟩
  have hdiam (a b : ℝ) (ha : a∈E) (hb : b∈E) (hab : a≤b) : b-a≤5*r/ν := by
    obtain ⟨haI,haY,haW⟩ := ha
    obtain ⟨hbI,hbY,hbW⟩ := hb
    have hab0 : 0≤b-a := sub_nonneg.mpr hab
    have habL : b-a≤L := by linarith [haI.1,hbI.2]
    have hsub : Icc a b⊆Icc 0 L := Icc_subset_Icc haI.1 hbI.2
    have hWder (u : ℝ) (hu : u∈Icc a b) :
        HasDerivWithinAt W (rieszField α f (s+u) (Φ (s+u) s z).1-rieszField α f (s+u) (Φ (s+u) s z').1) (Icc a b) u := by
      have hU := hwin u (hsub hu)
      have hd (q : Phase) := hframe.characteristics.deriv (s+u) hU s hs q
      have hx : MapsTo (fun t : ℝ=>s+t) (Icc a b) (profileTimeInterval T) := fun t ht=>hwin t (hsub ht)
      have hshift : HasDerivWithinAt (fun t : ℝ=>s+t) 1 (Icc a b) u := by
        exact ((hasDerivAt_id u).const_add s).hasDerivWithinAt
      have H (q : Phase) : HasDerivWithinAt (fun t=>Φ (s+t) s q) (vlasovField α f (s+u) (Φ (s+u) s q)) (Icc a b) u := by
        have HH := (hd q).scomp u hshift hx
        rw [one_smul] at HH
        convert HH using 1 <;> rfl
      have hp (q : Phase) := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (H q)
      exact (hp z).sub (hp z')
    have hYder (u : ℝ) (hu : u∈Icc a b) : HasDerivWithinAt Y (W u) (Icc a b) u := by
      have hU := hwin u (hsub hu)
      have hd (q : Phase) := hframe.characteristics.deriv (s+u) hU s hs q
      have hx : MapsTo (fun t : ℝ=>s+t) (Icc a b) (profileTimeInterval T) := fun t ht=>hwin t (hsub ht)
      have hshift : HasDerivWithinAt (fun t : ℝ=>s+t) 1 (Icc a b) u := by
        exact ((hasDerivAt_id u).const_add s).hasDerivWithinAt
      have H (q : Phase) : HasDerivWithinAt (fun t=>Φ (s+t) s q) (vlasovField α f (s+u) (Φ (s+u) s q)) (Icc a b) u := by
        have HH := (hd q).scomp u hshift hx
        rw [one_smul] at HH
        convert HH using 1 <;> rfl
      have hp (q : Phase) := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (H q)
      exact (hp z).sub (hp z')
    have hYbound (u : ℝ) (hu : u∈Icc a b) : ‖Y u‖≤M*(r+‖W a‖) := by
      have hcomp (q : Phase) : Φ (s+u) s q=Φ (s+u) (s+a) (Φ (s+a) s q) :=
        (hframe.characteristics.composition (s+u) (hwin u (hsub hu)) (s+a) (hwin a haI) s hs q).symm
      have H := hLip (s+a) (hwin a haI) (s+u) ⟨by linarith [hu.1],(hwin u (hsub hu)).2⟩
        (Φ (s+a) s z) (Φ (s+a) s z')
      rw [←hcomp z,←hcomp z'] at H
      refine (norm_fst_le _).trans (H.trans (mul_le_mul_of_nonneg_left ?_ hM))
      rw [Prod.norm_def]
      exact max_le (by change ‖Y a‖≤r+‖W a‖; linarith [haY,norm_nonneg (W a)]) (by change ‖W a‖≤r+‖W a‖; linarith)
    have hE (u : ℝ) (hu : u∈Icc a b) :
        ‖rieszField α f (s+u) (Φ (s+u) s z).1-rieszField α f (s+u) (Φ (s+u) s z').1‖≤D*(r+‖W a‖) := by
      have H := hfield (s+u) (hwin u (hsub hu)) ((Φ (s+u) s z).1,0) ((Φ (s+u) s z').1,0)
      have H' : ‖rieszField α f (s+u) (Φ (s+u) s z).1-rieszField α f (s+u) (Φ (s+u) s z').1‖≤K*‖Y u‖ := by
        simpa [Y,position,phaseDist,phaseNorm,phaseNormSq,Prod.fst_sub,Prod.snd_sub,Real.sqrt_sq_eq_abs,abs_norm] using H
      exact H'.trans ((mul_le_mul_of_nonneg_left (hYbound u hu) hK).trans_eq (by unfold D; ring))
    have hWbound (u : ℝ) (hu : u∈Icc a b) : ‖W u-W a‖≤D*(r+‖W a‖)*(b-a) := by
      have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hWder hE (left_mem_Icc.mpr hab) hu
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)] at H
      exact H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 a) (by positivity))
    let R (u : ℝ) := Y u-(u-a)•W a
    have hRder (u : ℝ) (hu : u∈Icc a b) : HasDerivWithinAt R (W u-W a) (Icc a b) u :=
      (hYder u hu).sub (by simpa only [one_smul,id_eq] using (((hasDerivAt_id u).sub_const a).smul_const (W a)).hasDerivWithinAt)
    have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hRder hWbound (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    have hRa : R a=Y a := by simp [R]
    rw [hRa,Real.norm_eq_abs,abs_of_nonneg hab0] at H
    have H' : (b-a)*‖W a‖≤2*r+D*(r+‖W a‖)*(b-a)*(b-a) := by
      have ht := norm_sub_le (Y b-Y a) (R b-Y a)
      have he : (Y b-Y a)-(R b-Y a)=(b-a)•W a := by unfold R; abel
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hab0] at ht
      have H'' := norm_sub_le (Y b) (Y a)
      linarith
    have hLD' : D*(b-a)≤1/2 := (mul_le_mul_of_nonneg_left habL hD).trans hLD
    have hL' : b-a≤1 := habL.trans hL1
    have H₁ := mul_le_mul_of_nonneg_right hLD' (show 0≤(r+‖W a‖)*(b-a) by positivity)
    have H₂ := mul_le_mul_of_nonneg_left hL' hr.le
    have H₃ : (b-a)*ν≤(b-a)*‖W a‖ := mul_le_mul_of_nonneg_left haW hab0
    apply (le_div_iff₀ hν).mpr
    nlinarith only [H',H₁,H₂,H₃]
  by_cases hne : E.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]; exact bot_le
  obtain ⟨a,ha⟩ := hne
  have hsub : E⊆Icc (a-5*r/ν) (a+5*r/ν) := by
    intro b hb
    rcases le_total a b with hab|hab
    · have H := hdiam a b ha hb hab
      exact ⟨by linarith [show 0≤5*r/ν by positivity],by linarith⟩
    · have H := hdiam b a hb ha hab
      exact ⟨by linarith,by linarith [show 0≤5*r/ν by positivity]⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

end RieszChaos.ProofsB
