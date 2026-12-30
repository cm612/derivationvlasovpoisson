module

public import RieszChaos.ProofsB.Cut.MovingUpdate
public import RieszChaos.ProofsB.S4.S4S1First

@[expose] public section
namespace RieszChaos.ProofsB
open scoped ContDiff

def cut_flow_smooth (D : CutTrial) : Prop :=
  ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => D.flow.Φ p.1 p.2.1 p.2.2)

theorem cut_moving_base (D : CutTrial) (hf : cut_flow_smooth D) {N : ℕ} (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => independentPath D.flow.Φ p.2.1 p.1 (p.2.2 k)) := by
  have hz : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => p.2.2 k) :=
    (contDiff_apply ℝ (fun _ : Fin N => Phase) k).comp contDiff_snd.snd
  exact ContDiff.comp hf ((contDiff_snd.fst.add contDiff_fst).prodMk
    (contDiff_snd.fst.prodMk hz))

theorem cut_moving_force (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → Phase}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun p => predictionQ D.α D.χ D.row N l
      (position (f p - g p)) (velocity (f p - g p))) := by
  have h := contDiff_predictionQ' (α := D.α) D.hχ D.row hN hl
  exact (h.of_le (by norm_cast : (1:WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (hf.sub hg)

end RieszChaos.ProofsB
