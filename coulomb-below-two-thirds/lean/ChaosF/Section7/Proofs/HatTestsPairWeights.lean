module

public import ChaosF.Section7.Proofs.HatTestsPairMeas

/-! # Measurable weighted suffix visits, in either orientation -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7 Classical
open scoped ENNReal

/-- Swapping the labels reverses both position differences but not
the gate, speed, or visit radius. -/
theorem hat_tests_fine_symm {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (κ r : ℝ) (i j : Fin N) (J : Set ℝ) :
    let y a b t := ypos F L false Z a b t +
      if F.mult L.I.a Z a b = 0 then 0 else Qhat F L χ Zh Z a b t
    Fine F L false Z y κ r J i j ↔ Fine F L false Z y κ r J j i := by
  intro y
  have hs : spd F L false Z i j = spd F L false Z j i := by
    unfold spd Pred.rel
    simp only [Prod.snd_sub, norm_sub_rev]
  have hy (t : ℝ) : ‖y i j t‖ = ‖y j i t‖ := by
    have h₁ : ypos F L false Z j i t = -ypos F L false Z i j t := by
      simp only [ypos,Pred.dz,Prod.fst_sub,neg_sub]
    have h₂ : Qhat F L χ Zh Z j i t = -Qhat F L χ Zh Z i j t := by
      simp only [Qhat,dzQ,neg_sub]
    unfold y
    rw [← cap_mult_symm L.I.a Z i j,h₁,h₂]
    split_ifs
    · rw [add_zero,add_zero,norm_neg]
    · rw [← neg_add,norm_neg]
  unfold Fine
  rw [hs]
  simp only [hy]
  exact and_congr_left (fun _ => ne_comm)

/-- Exact measurability of both translated visit prices on any
measurable family of hatted and reconstructed arrays, after a
measurable local speed or survivor restriction. -/
theorem hat_tests_pair_weight_meas {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hχ : RadialCutoff χ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) (κ z : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (Zh Z : Ω → Config N) (hZh : Measurable Zh)
    (hZ : Measurable Z) (A : Set Ω) (hA : MeasurableSet A) (price : ℝ) :
    let y ω a b t := ypos F L false (Z ω) a b t +
      if F.mult L.I.a (Z ω) a b = 0 then 0 else Qhat F L χ (Zh ω) (Z ω) a b t
    Measurable (fun ω => if ω ∈ A ∧ Fine F L false (Z ω) (y ω) κ z (Icc L.I.b L.T') i j
      then ENNReal.ofReal price else 0) := by
  classical
  intro y
  have H := (hZh.prodMk hZ) (hat_tests_pair_meas L χ P hP Bs T pad Cf cf hχ h hL i j (κ*z))
  have hA' : MeasurableSet {ω | ω ∈ A ∧ Fine F L false (Z ω) (y ω) κ z (Icc L.I.b L.T') i j} := by
    have hE : {ω | Fine F L false (Z ω) (y ω) κ z (Icc L.I.b L.T') i j} =
      (fun ω => (Zh ω, Z ω)) ⁻¹'
        {p : Config N × Config N | Fine F L false p.2 (fun i j t =>
          ypos F L false p.2 i j t + if F.mult L.I.a p.2 i j = 0 then 0 else Qhat F L χ p.1 p.2 i j t)
            1 (κ*z) (Icc L.I.b L.T') i j} := by
      ext ω
      simp [y,Fine]
    change MeasurableSet (A ∩ {ω | Fine F L false (Z ω) (y ω) κ z (Icc L.I.b L.T') i j})
    rw [hE]
    exact hA.inter H
  exact Measurable.ite hA' measurable_const measurable_const

end ChaosF.Proofs
