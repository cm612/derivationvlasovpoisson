module

public import RieszChaos.ProofsB.Cut.MovingPaths
public import RieszChaos.ProofsB.Cut.MovingFactors
public import RieszChaos.ProofsB.Cut.MovingRules
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace RieszChaos.ProofsB
open scoped InnerProductSpace

def cut_moving_symbol (D : CutTrial) (N : ℕ) : Prop :=
  CutParam (fun t => D.a N (flowClamp D.T t))

theorem cut_param_inner {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ → X → Pos} (hf : CutParam f) (hg : CutParam g) :
    CutParam (fun t x => ⟪f t x,g t x⟫_ℝ) :=
  cut_param_map₂ hf hg (fun p => ⟪p.1,p.2⟫_ℝ) (contDiff_fst.inner ℝ contDiff_snd)

noncomputable def cut_moving_path (D : CutTrial) (n N : ℕ) (i j k : Fin N)
    (t : ℝ) (x : ℝ × Config N) : Phase :=
  predictedPath D.α D.χ D.row D.flow.Φ n x.1 N i j k (t - x.1) x.2

theorem cut_moving_path_smooth (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j k : Fin N) :
    CutParam (cut_moving_path D n N i j k) := by
  apply cut_param_smooth
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => (p.1 - p.2.1,p.2)) :=
    (contDiff_fst.sub contDiff_snd.fst).prodMk contDiff_snd
  exact (cut_moving_predicted D hf n hN i j k).comp hm

noncomputable def cut_moving_raw (D : CutTrial) (n N : ℕ) (i j : Fin N)
    (t : ℝ) (x : ℝ × Config N) :=
  let zi := cut_moving_path D n N i j i t x
  let zj := cut_moving_path D n N i j j t x
  ⟪D.a N (flowClamp D.T t) zi - D.a N (flowClamp D.T t) zj,
    predictionForce D.α D.χ D.row N (position zi - position zj)⟫_ℝ *
    (1 - D.χ (‖velocity zi - velocity zj‖ / signW D.row N))

theorem cut_moving_raw_eq (D : CutTrial) (n N : ℕ) (i j : Fin N)
    (s u : ℝ) (Z : Config N) :
    cut_moving_raw D n N i j (s+u) (s,Z) = cut_raw D n N s i j u Z := by
  simp only [cut_moving_raw,cut_moving_path,add_sub_cancel_left,cut_raw,cutPredictedSymbol]

set_option maxHeartbeats 470000 in
theorem cut_moving_raw_regular (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N) (i j : Fin N) :
    CutParam (cut_moving_raw D n N i j) := by
  have h₁ := cut_moving_path_smooth D hf n hN i j i
  have h₂ := cut_moving_path_smooth D hf n hN i j j
  have hY := cut_param_sub (cut_param_map h₁ (g := position) contDiff_fst)
    (cut_param_map h₂ (g := position) contDiff_fst)
  have hV := cut_param_sub (cut_param_map h₁ (g := velocity) contDiff_snd)
    (cut_param_map h₂ (g := velocity) contDiff_snd)
  have hA := cut_param_sub (cut_param_comp h₁ ha) (cut_param_comp h₂ ha)
  exact cut_param_mul (cut_param_inner hA (cut_param_map hY (cut_moving_kernel D hN)))
    (cut_param_map hV (cut_moving_velocity D hN))

end RieszChaos.ProofsB
