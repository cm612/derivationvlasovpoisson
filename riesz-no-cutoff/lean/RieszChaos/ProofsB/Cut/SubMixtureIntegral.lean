module

public import RieszChaos.ProofsB.Cut.SubMixtureWindow
public import RieszChaos.ProofsB.Cut.SubMixtureAnnulusReg
public import RieszChaos.ProofsB.Cut.MovingBase

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem cut_sub_param_retime {F : ℝ → X → Y} (hF : CutParam F) {r : ℝ → ℝ}
    (hr : Continuous r) : CutParam (fun t x => F (r t) x) := by
  have hmap : Continuous (fun q : ℝ × X => (r q.1,q.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  exact ⟨hF.cont.comp hmap,fun t => hF.diff (r t),hF.der.comp hmap⟩

set_option maxHeartbeats 720000 in
/-- Triangular integration along the generating characteristics, with
arbitrary time-continuous coefficients having continuous phase jets. -/
theorem cut_sub_triangular_smooth (D : CutTrial) (hΦ : cut_flow_smooth D)
    [FiniteDimensional ℝ Y] (β : ℝ → Phase × Phase → Y) (hβ : CutParam β) (L : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × Phase × Phase => ∫ u in (0:ℝ)..L,
      (1-u/L) • β (micClamp D.T (q.1+u))
        (D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.1,
          D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.2)) := by
  let F (t : ℝ) (q : ℝ × Phase × Phase) :=
    (D.flow.Φ t q.1 q.2.1,D.flow.Φ t q.1 q.2.2)
  have hF : CutParam F := by
    apply cut_param_smooth
    exact (hΦ.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))).prodMk
      (hΦ.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)))
  let G (t : ℝ) (q : ℝ × Phase × Phase) :=
    (1-(t-q.1)/L) • β (micClamp D.T t) (F (micClamp D.T t) q)
  have hG : CutParam G := by
    have ht := micClamp_continuous D.T
    exact cut_param_map₂ (cut_param_smooth (contDiff_const.sub
      ((contDiff_fst.sub contDiff_snd.fst).div_const L)))
      (cut_param_comp (cut_sub_param_retime hF ht) (cut_sub_param_retime hβ ht))
      (fun p : ℝ × Y => p.1 • p.2) (contDiff_fst.smul contDiff_snd)
  have h := cut_sub_vector_offset hG L
  have he (q : ℝ × Phase × Phase) : (∫ u in (0:ℝ)..L, G (q.1+u) q) =
      ∫ u in (0:ℝ)..L, (1-u/L) • β (micClamp D.T (q.1+u))
        (D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.1,
          D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.2) := by
    unfold G F
    simp only [add_sub_cancel_left]
  simpa only [he] using h

theorem cut_sub_mix_A_smooth (D : CutTrial) (hΦ : cut_flow_smooth D)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (L : ℝ) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase × Phase =>
      midAClamped D.α D.T D.χ c B ν L (D.F N) D.flow.Φ p.1 p.2.1 p.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))) := by
  obtain ⟨hβc,hβd,hβg⟩ := cut_sub_mix_centered_annulus_reg D hm hN hc hcB hν
  let β (t : ℝ) (p : Phase × Phase) := midAnnulusClamped D.α D.T D.χ c B ν (D.F N) t p.1 p.2
  have hβ : CutParam β := ⟨hβc,fun t p => hβd t p,hβg⟩
  refine (cut_sub_triangular_smooth D hΦ β hβ L).contDiffOn.congr ?_
  intro p hp
  unfold midAClamped β
  rw [micClamp_of_mem hp.1]

end RieszChaos.ProofsB
