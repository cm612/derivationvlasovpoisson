module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.ShellVisits
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential

/-! Version for two laws of
`RieszChaos.ProofsB.ShellVisits`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB

lemma trajectory_diff_hasDeriv_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r r' : ℝ}
    (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (_hrr' : r ≤ r') (x v₁ v₂ : Pos) :
    (∀ t ∈ Ico 0 (r' - r),
      HasDerivWithinAt (fun t' : ℝ =>
        position (Φ (r + t') r (x, v₁)) - position (Φ (r + t') r (x, v₂)))
        (velocity (Φ (r + t) r (x, v₁)) - velocity (Φ (r + t) r (x, v₂))) (Ici t) t) ∧
    (∀ t ∈ Ico 0 (r' - r),
      HasDerivWithinAt (fun t' : ℝ =>
        velocity (Φ (r + t') r (x, v₁)) - velocity (Φ (r + t') r (x, v₂)))
        (rieszField α f (r + t) (position (Φ (r + t) r (x, v₁))) -
        rieszField α f (r + t) (position (Φ (r + t) r (x, v₂)))) (Ici t) t) := by
  have hcoord : ∀ (t : ℝ) (ht : t ∈ Ico 0 (r' - r)) (z : Phase),
      HasDerivWithinAt (fun t' : ℝ => Φ (r + t') r z)
        (vlasovField α f (r + t) (Φ (r + t) r z)) (Ici t) t := by
    intro t ht z
    have ht0 : 0 ≤ t := ht.1
    have htlt : t < r' - r := ht.2
    have hτmem : r + t ∈ profileTimeInterval T :=
      ⟨by linarith [hr.1, ht0], by linarith [hr'.2, htlt]⟩
    have hτlt : r + t < T + 1 := by linarith [hr'.2, htlt]
    have hbase := hasDerivWithinAt_Ici_of_profile (T := T) (by linarith [hr.1, ht0]) hτlt
      (hframe.characteristics.deriv (r + t) hτmem r hr z)
    have hlin : HasDerivWithinAt (fun t' : ℝ => r + t') 1 (Ici t) t := by
      simpa using ((hasDerivAt_id t).const_add r).hasDerivWithinAt
    have hmaps : MapsTo (fun t' : ℝ => r + t') (Ici t) (Ici (r + t)) := by
      intro t' ht'
      have ht'le : t ≤ t' := ht'
      exact show r + t ≤ r + t' by linarith
    have hcomp := hbase.scomp t hlin hmaps
    convert hcomp using 1
    · funext t'; rfl
    · simp [vlasovField, velocity]
  constructor
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hpos1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hpos2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hpos := hpos1.sub hpos2
    convert hpos using 1
    · funext t'; simp [position]
    · simp [vlasovField, velocity]
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hvel1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hvel2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hvel := hvel1.sub hvel2
    convert hvel using 1
    · funext t'; simp [velocity]
    · simp [vlasovField, position, velocity]

lemma field_lipschitz_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ x₁ x₂ : Pos,
      ‖rieszField α f t x₁ - rieszField α f t x₂‖ ≤ L * ‖x₁ - x₂‖ := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  refine ⟨L, hL0, fun t ht x₁ x₂ => ?_⟩
  have h := hL t ht ((x₁, (0 : Pos)) : Phase) ((x₂, (0 : Pos)) : Phase)
  simpa [position, phaseDist_same_vel] using h

lemma trajectory_continuousOn_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r r' : ℝ}
    (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (_hrr' : r ≤ r') (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r + t) r z) (Icc 0 (r' - r)) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hprod : ContinuousOn (fun t : ℝ => Φ (r + t) 0 (Φ 0 r z))
      (Icc 0 (r' - r)) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      hframe.characteristics.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun t : ℝ => ((r + t, Φ 0 r z) : ℝ × Phase))
        (Icc 0 (r' - r)) := by
      refine (continuousOn_const.add continuousOn_id).prodMk continuousOn_const
    refine h1.comp h2 ?_
    intro t ht
    refine ⟨?_, mem_univ _⟩
    refine ⟨?_, ?_⟩
    · linarith [hr.1, ht.1]
    · have htle : t ≤ r' - r := ht.2
      linarith [hr'.2]
  refine hprod.congr ?_
  intro t ht
  have hmem : r + t ∈ profileTimeInterval T := by
    refine ⟨?_, ?_⟩
    · linarith [hr.1, ht.1]
    · have htle : t ≤ r' - r := ht.2
      linarith [hr'.2]
  exact (hframe.characteristics.composition (r + t) hmem 0 h0 r hr z).symm

lemma trajectory_diff_continuousOn_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r r' : ℝ}
    (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (hrr' : r ≤ r') (z₁ z₂ : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r + t) r z₁) (Icc 0 (r' - r)) ∧
    ContinuousOn (fun t : ℝ => Φ (r + t) r z₂) (Icc 0 (r' - r)) :=
  ⟨trajectory_continuousOn_gen hframe hr hr' hrr' z₁,
   trajectory_continuousOn_gen hframe hr hr' hrr' z₂⟩

theorem trajectory_position_taylor_forward_aux_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ profileTimeInterval T, ∀ x₁ x₂ : Pos,
      ‖rieszField α f t x₁ - rieszField α f t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {r r' : ℝ} (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (hrr' : r ≤ r') (x v₁ v₂ : Pos) (hLs : L * (r' - r) ^ 2 ≤ 1) :
    ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
        (r' - r) • (v₁ - v₂)‖ ≤
      (L / 2) * (r' - r) ^ 3 * ‖v₁ - v₂‖ := by
  set s : ℝ := r' - r with hsdef
  have hs0 : 0 ≤ s := sub_nonneg.mpr hrr'
  set a : ℝ → Pos := fun t =>
    position (Φ (r + t) r (x, v₁)) - position (Φ (r + t) r (x, v₂)) with ha
  set b : ℝ → Pos := fun t =>
    velocity (Φ (r + t) r (x, v₁)) - velocity (Φ (r + t) r (x, v₂)) with hb
  set b' : ℝ → Pos := fun t =>
    rieszField α f (r + t) (position (Φ (r + t) r (x, v₁))) -
      rieszField α f (r + t) (position (Φ (r + t) r (x, v₂))) with hb'
  have hcont1 := (trajectory_diff_continuousOn_gen hframe hr hr' hrr' (x, v₁) (x, v₂)).1
  have hcont2 := (trajectory_diff_continuousOn_gen hframe hr hr' hrr' (x, v₁) (x, v₂)).2
  have ha_cont : ContinuousOn a (Icc 0 s) :=
    (continuous_fst.comp_continuousOn hcont1).sub (continuous_fst.comp_continuousOn hcont2)
  have hb_cont : ContinuousOn b (Icc 0 s) :=
    (continuous_snd.comp_continuousOn hcont1).sub (continuous_snd.comp_continuousOn hcont2)
  have hder := trajectory_diff_hasDeriv_gen (hframe := hframe) hr hr' hrr' x v₁ v₂
  have ha_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt a (b t) (Ici t) t := by
    intro t ht
    have h := hder.1 t (by simpa [hsdef] using ht)
    simpa [ha, hb, position, velocity] using h
  have hb_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt b (b' t) (Ici t) t := by
    intro t ht
    have h := hder.2 t (by simpa [hsdef] using ht)
    simpa [hb, hb', position, velocity] using h
  have hb'_bound : ∀ t ∈ Ico 0 s, ‖b' t‖ ≤ L * ‖a t‖ := by
    intro t ht
    have hmem : r + t ∈ profileTimeInterval T := by
      refine ⟨?_, ?_⟩
      · linarith [hr.1, hs0, ht.1]
      · have htlt : t < s := ht.2
        have h1 : r + t < r' := by linarith
        exact le_of_lt (lt_of_lt_of_le h1 hr'.2)
    have h := hL (r + t) hmem
      (position (Φ (r + t) r (x, v₁))) (position (Φ (r + t) r (x, v₂)))
    simpa [a, b'] using h
  have ha0 : a 0 = 0 := by
    simp [ha, position, hframe.characteristics.identity r hr]
  have hmain := second_order_approx_right (E := Pos) (s := s) (L := L) hs0 hL0
    ha_cont hb_cont ha_deriv hb_deriv hb'_bound ha0 hLs
  have hmem_s : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  have h := hmain s hmem_s
  have hb0 : b 0 = v₁ - v₂ := by
    simp [b, hframe.characteristics.identity r hr, velocity]
  have hsval : r + s = r' := by simp [hsdef]
  have ha_s : a s = position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) := by
    simp [a, hsval]
  rw [← ha_s, ← hb0]
  exact h

lemma trajectory_diff_hasDeriv_neg_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r r' : ℝ}
    (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (_hrr' : r' ≤ r) (x v₁ v₂ : Pos) :
    (∀ t ∈ Ico 0 (r - r'),
      HasDerivWithinAt (fun t' : ℝ =>
        position (Φ (r - t') r (x, v₁)) - position (Φ (r - t') r (x, v₂)))
        (-(velocity (Φ (r - t) r (x, v₁)) - velocity (Φ (r - t) r (x, v₂)))) (Ici t) t) ∧
    (∀ t ∈ Ico 0 (r - r'),
      HasDerivWithinAt (fun t' : ℝ =>
        velocity (Φ (r - t') r (x, v₁)) - velocity (Φ (r - t') r (x, v₂)))
        (-(rieszField α f (r - t) (position (Φ (r - t) r (x, v₁))) -
        rieszField α f (r - t) (position (Φ (r - t) r (x, v₂))))) (Ici t) t) := by
  have hcoord : ∀ (t : ℝ) (ht : t ∈ Ico 0 (r - r')) (z : Phase),
      HasDerivWithinAt (fun t' : ℝ => Φ (r - t') r z)
        (- vlasovField α f (r - t) (Φ (r - t) r z)) (Ici t) t := by
    intro t ht z
    have ht0 : 0 ≤ t := ht.1
    have htlt : t < r - r' := ht.2
    have hτmem : r - t ∈ profileTimeInterval T :=
      ⟨by linarith [hr'.1, htlt], by linarith [hr.2]⟩
    have hτpos : 0 < r - t := by linarith [hr'.1, htlt]
    have hτle : r - t ≤ T + 1 := by linarith [hr.2]
    have hleft := hasDerivWithinAt_Iic_of_profile (T := T) hτpos hτle
      (hframe.characteristics.deriv (r - t) hτmem r hr z)
    have hlin : HasDerivWithinAt (fun t' : ℝ => r - t') (-1) (Ici t) t := by
      have h := (hasDerivAt_id t).const_sub r
      simpa using h.hasDerivWithinAt
    have hmaps : MapsTo (fun t' : ℝ => r - t') (Ici t) (Iic (r - t)) := by
      intro t' ht'
      have ht'le : t ≤ t' := ht'
      exact show r - t' ≤ r - t by linarith
    have hcomp := hleft.scomp t hlin hmaps
    convert hcomp using 1
    · funext t'; rfl
    · simp
  constructor
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hpos1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hpos2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hpos := hpos1.sub hpos2
    convert hpos using 1
    · funext t'; simp [position]
    · simp [vlasovField, position, velocity]
      abel
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hvel1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hvel2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hvel := hvel1.sub hvel2
    convert hvel using 1
    · funext t'; simp [velocity]
    · simp [vlasovField, position, velocity]
      abel

lemma trajectory_continuousOn_neg_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r r' : ℝ}
    (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (_hrr' : r' ≤ r) (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r - t) r z) (Icc 0 (r - r')) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hprod : ContinuousOn (fun t : ℝ => Φ (r - t) 0 (Φ 0 r z))
      (Icc 0 (r - r')) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      hframe.characteristics.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun t : ℝ => ((r - t, Φ 0 r z) : ℝ × Phase))
        (Icc 0 (r - r')) := by
      refine (continuousOn_const.sub continuousOn_id).prodMk continuousOn_const
    refine h1.comp h2 ?_
    intro t ht
    have htle : t ≤ r - r' := ht.2
    have ht0 : 0 ≤ t := ht.1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hr'.1, htle]
    · linarith [hr.2, ht0]
  refine hprod.congr ?_
  intro t ht
  have htle : t ≤ r - r' := ht.2
  have ht0 : 0 ≤ t := ht.1
  have hmem : r - t ∈ profileTimeInterval T :=
    ⟨by linarith [hr'.1, htle], by linarith [hr.2, ht0]⟩
  exact (hframe.characteristics.composition (r - t) hmem 0 h0 r hr z).symm

theorem trajectory_position_taylor_backward_aux_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ profileTimeInterval T, ∀ x₁ x₂ : Pos,
      ‖rieszField α f t x₁ - rieszField α f t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {r r' : ℝ} (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (hrr' : r' ≤ r) (x v₁ v₂ : Pos) (hLs : L * (r - r') ^ 2 ≤ 1) :
    ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
        (r' - r) • (v₁ - v₂)‖ ≤
      (L / 2) * (r - r') ^ 3 * ‖v₁ - v₂‖ := by
  set s : ℝ := r - r' with hsdef
  have hs0 : 0 ≤ s := sub_nonneg.mpr hrr'
  set a : ℝ → Pos := fun t =>
    position (Φ (r - t) r (x, v₁)) - position (Φ (r - t) r (x, v₂)) with ha
  set b : ℝ → Pos := fun t =>
    -(velocity (Φ (r - t) r (x, v₁)) - velocity (Φ (r - t) r (x, v₂))) with hb
  set b' : ℝ → Pos := fun t =>
    rieszField α f (r - t) (position (Φ (r - t) r (x, v₁))) -
      rieszField α f (r - t) (position (Φ (r - t) r (x, v₂))) with hb'
  have hcont1 := trajectory_continuousOn_neg_gen hframe hr hr' hrr' (x, v₁)
  have hcont2 := trajectory_continuousOn_neg_gen hframe hr hr' hrr' (x, v₂)
  have ha_cont : ContinuousOn a (Icc 0 s) :=
    (continuous_fst.comp_continuousOn hcont1).sub (continuous_fst.comp_continuousOn hcont2)
  have hb_cont : ContinuousOn b (Icc 0 s) :=
    ((continuous_snd.comp_continuousOn hcont1).sub
      (continuous_snd.comp_continuousOn hcont2)).neg
  have hder := trajectory_diff_hasDeriv_neg_gen (hframe := hframe) hr hr' hrr' x v₁ v₂
  have ha_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt a (b t) (Ici t) t := by
    intro t ht
    have h := hder.1 t (by simpa [hsdef] using ht)
    convert h using 1
  have hb_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt b (b' t) (Ici t) t := by
    intro t ht
    have h := hder.2 t (by simpa [hsdef] using ht)
    have hneg := h.neg
    convert hneg using 1
    simp [hb', position]
  have hb'_bound : ∀ t ∈ Ico 0 s, ‖b' t‖ ≤ L * ‖a t‖ := by
    intro t ht
    have hmem : r - t ∈ profileTimeInterval T := by
      refine ⟨?_, ?_⟩
      · have htlt : t < s := ht.2
        linarith [hr'.1, htlt]
      · have ht0 : 0 ≤ t := ht.1
        linarith [hr.2, ht0]
    have h := hL (r - t) hmem
      (position (Φ (r - t) r (x, v₁))) (position (Φ (r - t) r (x, v₂)))
    simpa [a, b'] using h
  have ha0 : a 0 = 0 := by
    simp [ha, position, hframe.characteristics.identity r hr]
  have hmain := second_order_approx_right (E := Pos) (s := s) (L := L) hs0 hL0
    ha_cont hb_cont ha_deriv hb_deriv hb'_bound ha0 hLs
  have hmem_s : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  have h := hmain s hmem_s
  have hb0 : b 0 = -(v₁ - v₂) := by
    simp [b, velocity, hframe.characteristics.identity r hr]
  have hsval : r - s = r' := by simp [hsdef]
  have ha_s : a s = position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) := by
    simp [a, hsval]
  rw [← ha_s]
  have hgoal : a s - (r' - r) • (v₁ - v₂) = a s - s • b 0 := by
    have hsr : r' - r = -s := by simp [hsdef]
    rw [hsr, neg_smul, hb0, smul_neg, sub_neg_eq_add]
  rw [hgoal]
  have hb0norm : ‖b 0‖ = ‖v₁ - v₂‖ := by rw [hb0, norm_neg]
  rw [← hb0norm]
  exact h

theorem trajectory_position_taylor_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  obtain ⟨L, hL0, hL⟩ := field_lipschitz_bound_gen hbase.toGPath
  refine ⟨L, hL0, fun r hr r' hr' hLr x v₁ v₂ => ?_⟩
  rcases le_total r r' with hrr | hrr
  · have habs : |r' - r| = r' - r := abs_of_nonneg (sub_nonneg.mpr hrr)
    have h := trajectory_position_taylor_forward_aux_gen hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h
  · have habs : |r' - r| = r - r' := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrr)]; ring
    have h := trajectory_position_taylor_backward_aux_gen hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h

lemma flow_space_continuous_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ t 0 z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn.continuousOn
  have hmaps : MapsTo (fun z : Phase => ((t, z) : ℝ × Phase)) univ
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)

lemma flow_space_continuous_backward_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ 0 t z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward.continuousOn
  have hmaps : MapsTo (fun z : Phase => ((t, z) : ℝ × Phase)) univ
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)

lemma flow_two_time_continuous_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r r' : ℝ}
    (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ r' r z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hfun : (fun z : Phase => Φ r' r z) = fun z => Φ r' 0 (Φ 0 r z) := by
    funext z
    exact (hframe.characteristics.composition r' hr' 0 h0 r hr z).symm
  rw [hfun]
  exact (flow_space_continuous_gen hframe hr').comp (flow_space_continuous_backward_gen hframe hr)

lemma density_value_bound_of_baseProfile_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z ≤ M := by
  obtain ⟨C, hC0, hC⟩ := schwartz_value_bound_gen hbase
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h := hC t ht z
  have hpos : 0 ≤ f t z := hbase.nonnegative t ht z
  rw [Real.norm_eq_abs, abs_of_nonneg hpos] at h
  have hbase1 : (1 : ℝ) ≤ 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have hrp : (1 + phaseNormSq z) ^ (-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase1 (by norm_num)
  exact h.trans (mul_le_of_le_one_right hC0 hrp)

theorem visit_bound_one_time_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
        vlasovMeasure lawD 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} ≤
          ENNReal.ofReal (C * a ^ 3) := by
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound_law hbase
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hV, ENNReal.ofReal_toReal hUfin]
  refine ⟨R * V, mul_nonneg hR0 hV0, fun r hr a ha z' => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩; linarith [hr.1, hr.2]
  set x₀ : Pos := position (Φ r 0 z') with hx₀
  set A : Set Phase := {w : Phase | ‖position w - x₀‖ ≤ a} with hA
  have hAmeas : MeasurableSet A :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      measurableSet_Iic)
  have hpush : vlasovMeasure lawD 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} = vlasovMeasure lawD r A := by
    have hpre : {z : Phase | ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} =
        (Φ r 0) ⁻¹' A := by
      ext z; simp [A, x₀]
    rw [hpre]
    exact ((hbase.lawD_pushes Φ hframe.characteristics r hr).1).measure_preimage hAmeas.nullMeasurableSet
  rw [hpush]
  have hfmeas : Measurable (fun w : Phase => ENNReal.ofReal (lawD r w)) :=
    (hbase.lawD_cont r hr).measurable.ennreal_ofReal
  have hprod : ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (lawD r w)) w
        ∂(volume : Measure Phase) =
      ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (lawD r w)) (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact lintegral_prod _ (hfmeas.indicator hAmeas).aemeasurable
  have hsec_le : ∀ x : Pos,
      (∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (lawD r w)) (x, v)
        ∂(volume : Measure Pos)) ≤
        (Metric.closedBall x₀ a).indicator (fun _ => ENNReal.ofReal R) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (lawD r w)) (x, v) =
            ENNReal.ofReal (lawD r (x, v)) := by
        intro v
        rw [Set.indicator_of_mem]
        have hnorm : ‖x - x₀‖ ≤ a := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx; exact hx
        simpa [A, position] using hnorm
      simp_rw [hval]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hbase.lawD_spatial_integrable hr x)
        (Filter.Eventually.of_forall fun v => (hbase.lawD_nonneg hr (x, v)))]
      have hnonneg : 0 ≤ spatialDensity lawD r x :=
        integral_nonneg fun v => (hbase.lawD_nonneg hr (x, v))
      refine ENNReal.ofReal_le_ofReal ?_
      exact (le_abs_self _).trans (hR r hr x)
    · rw [Set.indicator_of_notMem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (lawD r w)) (x, v) = 0 := by
        intro v
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [A, position] using hmem
      simp_rw [hval]
      simp
  have hcalc : vlasovMeasure lawD r A ≤
      ENNReal.ofReal ((R * V) * a ^ 3) := by
    calc vlasovMeasure lawD r A
        = ∫⁻ w in A, ENNReal.ofReal (lawD r w) ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, withDensity_apply _ hAmeas]
      _ = ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (lawD r w)) w
            ∂(volume : Measure Phase) := (lintegral_indicator hAmeas _).symm
      _ = ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (lawD r w)) (x, v)
            ∂(volume : Measure Pos) ∂(volume : Measure Pos) := hprod
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => ENNReal.ofReal R) x
            ∂(volume : Measure Pos) := lintegral_mono hsec_le
      _ = ENNReal.ofReal R * (volume : Measure Pos) (Metric.closedBall x₀ a) :=
          lintegral_indicator_const (measurableSet_closedBall) _
      _ = ENNReal.ofReal R * (ENNReal.ofReal (a ^ 3) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by
          rw [Measure.addHaar_closedBall (volume : Measure Pos) x₀ ha.le,
            finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal R * (ENNReal.ofReal (a ^ 3) * ENNReal.ofReal V) := by
          rw [hUeq]
      _ = ENNReal.ofReal ((R * V) * a ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR0]
          congr 1; ring
  exact hcalc

end RieszChaos.ProofsB
