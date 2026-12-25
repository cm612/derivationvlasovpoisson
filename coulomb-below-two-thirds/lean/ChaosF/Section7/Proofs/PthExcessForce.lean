module

public import ChaosF.Section7.Proofs.PthExcessPrimitive
public import ChaosF.Section7.Proofs.PthExcessWeight
public import ChaosF.Section7.Proofs.PthExcessRow
public import ChaosF.Section7.Proofs.PthRefForce

/-! # Time-weighted discrepancy separating the direct edge -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)

noncomputable def pth_excess_edge (b : Bool) (i k : Fin N) (t : ℝ) : ℝ :=
  let x u := (L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u k).1
  let y u := (Z u i).1 - (Z u k).1
  (∫ u in L.I.a..L.I.b, |t-u| * (charge N * ‖F.E.K N (y u) - F.E.K N (x u)‖)) +
    (∫ u in L.I.a..L.I.b, |t-u| * (charge N * ‖radialForce χ (F.E.K N) (scD N/4) (x u)‖))

noncomputable def pth_excess_other (b : Bool) (i k : Fin N) : ℝ :=
  (∑ j ∈ (Finset.univ.erase i).erase k, L.I.fdiff F.E Z (F.E.K N) b i j) +
    ∑ j ∈ (Finset.univ.erase i).erase k, pth_mark_ann F L Z χ b i j

theorem pth_excess_force {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf)
    (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hZ : F.E.Solution Z) (hχ : RadialCutoff χ) (b : Bool) (i k : Fin N) (hki : k ≠ i)
    (hh : L.I.h ≤ L.h') (hh' : 0 < L.h') (t : ℝ) (ht' : ∀ u ∈ Icc L.I.a L.I.b, |t-u| ≤ 4 * L.h')
    (B : ℝ) (hB : 0 ≤ B)
    (hfar : ∀ v ∈ Icc L.I.a L.I.b, ‖farImp F.E L.I χ (scD N) b (Z (L.I.from' b)) v i‖ ≤ B) :
    ‖∫ u in L.I.a..L.I.b, (t-u) • ((charge N • ∑ j ∈ Finset.univ.erase i,
      F.E.K N ((Z u i).1 - (Z u j).1)) - ChaosF.E F.E.f u (L.I.ref F.E Z b u i).1)‖ ≤
      9 * L.h' * B + 4 * L.h' * pth_excess_other F L Z χ b i k +
        pth_excess_edge F L Z χ b i k t := by
  let r := scD N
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
  have hs : L.I.from' b ∈ Icc L.I.a L.I.b := by cases b <;> simp [Step.from', ht.order]
  have hy := pth_excess_primitive L.I.a L.I.b _ t L.h' B ht.order hs hh'.le hB
    (ht.length.trans hh) ht' Y hY hfar
  have hk : k ∈ V := Finset.mem_erase.mpr ⟨hki,Finset.mem_univ _⟩
  have hc : ContinuousOn (fun u => t-u) (Icc L.I.a L.I.b) := continuousOn_const.sub continuousOn_id
  have hi (w : Fin N → ℝ → Pos) (hw : ∀ j ∈ V, ContinuousOn (w j) (Icc L.I.a L.I.b)) :
      IntervalIntegrable (fun u => (t-u) • ∑ j ∈ V, charge N • w j u) volume L.I.a L.I.b :=
    (hc.smul (continuousOn_finsetSum _ fun j hj =>
      (show ContinuousOn (fun _ : ℝ => charge N) (Icc L.I.a L.I.b) from continuousOn_const).smul
        (hw j hj))).intervalIntegrable_of_Icc ht.order
  have he (u : ℝ) := congrFun hsplit u
  simp only [Finset.smul_sum (s := Finset.univ.erase i) (r := charge N), he, smul_add]
  have hiy : IntervalIntegrable (fun u => (t-u) • Y u) volume L.I.a L.I.b := (hc.smul hY).intervalIntegrable_of_Icc ht.order
  rw [intervalIntegral.integral_add (hiy.add (hi f hf)) (hi g hg),
    intervalIntegral.integral_add hiy (hi f hf)]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hy
    (pth_excess_weight _ _ t L.h' ht.order ht' V k hk f hf)))
    (pth_excess_weight _ _ t L.h' ht.order ht' V k hk g hg)).trans_eq ?_)
  unfold pth_excess_other pth_excess_edge
  rw [mul_add (4 * L.h')]
  unfold Step.fdiff pth_mark_ann
  dsimp only [V,f,g,x,r]
  ring

end ChaosF.Proofs
