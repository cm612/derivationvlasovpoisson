module

public import ChaosF.Section7.Proofs.PthRefIntegral
public import ChaosF.Section4.Proofs.PointwiseFDiff

/-! # Exact exterior impulse plus force differences and the reference cutoff -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)

noncomputable def pth_ref_ann (b : Bool) (i j : Fin N) :=
  ∫ u in L.I.a..L.I.b, charge N * ‖radialForce χ (F.E.K N) (dPlus L.I.h N / 4)
    ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖

theorem pth_ref_force_radius (r : ℝ) {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf)
    (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hZ : F.E.Solution Z) (hχ : RadialCutoff χ) (b : Bool) (i : Fin N)
    (t : ℝ) (ht' : t ∈ Icc L.I.a L.I.b) :
    ‖(Z t i).2 - (L.I.ref F.E Z b t i).2‖ ≤ sSup ((fun v =>
      ‖farImp F.E L.I χ r b (Z (L.I.from' b)) v i‖) '' Icc L.I.a L.I.b) +
      (∑ j ∈ Finset.univ.erase i, L.I.fdiff F.E Z (F.E.K N) b i j) +
      ∑ j ∈ Finset.univ.erase i, (∫ u in L.I.a..L.I.b, charge N *
        ‖radialForce χ (F.E.K N) (r / 4) ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖) := by
  let V := Finset.univ.erase i
  let x := fun (j : Fin N) u => (L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1
  let f := fun (j : Fin N) u => F.E.K N ((Z u i).1 - (Z u j).1) - F.E.K N (x j u)
  let g := fun (j : Fin N) u => radialForce χ (F.E.K N) (r / 4) (x j u)
  let Y := fun u => (∑ j ∈ V, charge N • (F.E.K N (x j u) - g j u)) -
    ChaosF.E F.E.f u (L.I.ref F.E Z b u i).1
  have hp := pointwise_pair_cont hE hN L.I ht Z hZ b i
  have hf (j) (_ : j ∈ V) : ContinuousOn (f j) (Icc L.I.a L.I.b) :=
    (hp j).1.sub (hp j).2
  have hg (j) (_ : j ∈ V) : ContinuousOn (g j) (Icc L.I.a L.I.b) := by
    have hc := fun j => (pointwise_mark_cont hE L.I ht Z hZ b j).2
    have hx : ContinuousOn (x j) (Icc L.I.a L.I.b) := (hc i).fst.sub (hc j).fst
    exact (hχ.smooth.continuous.comp_continuousOn (hx.norm.div_const (r/4))).smul (hp j).2
  have hY : ContinuousOn Y (Icc L.I.a L.I.b) := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ ?_) (pointwise_field_cont hE L.I ht b Z i)
    intro j hj
    exact (show ContinuousOn (fun _ : ℝ => charge N) (Icc L.I.a L.I.b) from continuousOn_const).smul
      ((hp j).2.sub (hg j hj))
  have hsplit : (fun u => (∑ j ∈ Finset.univ.erase i, charge N • F.E.K N ((Z u i).1 - (Z u j).1)) -
      ChaosF.E F.E.f u (L.I.ref F.E Z b u i).1) =
      fun u => (Y u + ∑ j ∈ V, charge N • f j u) + ∑ j ∈ V, charge N • g j u := by
    funext u
    simp only [Y,f,V,smul_sub,Finset.sum_sub_distrib]
    abel
  have hv := congrArg Prod.snd (square_dev_prefix hE hN L.I ht hh Z hZ b i t ht')
  rw [hsplit] at hv
  change ‖(L.I.dev F.E Z b t i).2‖ ≤ _
  rw [hv]
  exact pth_ref_prefix L.I ht hh b t ht' V f g Y hf hg hY

theorem pth_ref_force {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf)
    (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hZ : F.E.Solution Z) (hχ : RadialCutoff χ) (b : Bool) (i : Fin N)
    (t : ℝ) (ht' : t ∈ Icc L.I.a L.I.b) :
    ‖(Z t i).2 - (L.I.ref F.E Z b t i).2‖ ≤ extA F L χ b (Z (L.I.from' b)) i +
      (∑ j ∈ Finset.univ.erase i, L.I.fdiff F.E Z (F.E.K N) b i j) +
      ∑ j ∈ Finset.univ.erase i, pth_ref_ann F L Z χ b i j :=
  pth_ref_force_radius F L Z χ (dPlus L.I.h N) hE hN ht hh hZ hχ b i t ht'

end ChaosF.Proofs
