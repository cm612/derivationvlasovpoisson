module
public import ChaosF.Section7.Proofs.CurShiftLocalMean
public import ChaosF.Section7.Proofs.CurShiftNearImpulse
public import ChaosF.Section7.Proofs.CurShiftCubeAverage
public import ChaosF.Section7.Proofs.CurShiftMultMass
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Exact local near impulse as a function of the two physical marks. -/
noncomputable def curNearMark (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (z z' : Phase) : ℝ :=
  charge N*∫ t in Icc L.I.a L.I.b,
    ‖F.KR ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)-
      outForce χ F.E.ζ (F.E.ε N) (rCur L) ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)‖

noncomputable def curPhysicalMark (N : ℕ) (z : Phase×Pos) : Phase :=
  (z.1.1-scRf N • z.2,z.1.2)

theorem cur_physical_mark_meas (N : ℕ) : Measurable (curPhysicalMark N) := by unfold curPhysicalMark; fun_prop

/-- The local multiplier row depends only on two physical marks. -/
noncomputable def curMultRow (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  charge N * scTau N * ∫ t in F.α..F.θ,
    let x := (F.E.φ t s z).1-(F.E.φ t s z').1
    let v := (F.E.φ F.α s z).2-(F.E.φ F.α s z').2
    ((scRf N^2+‖x‖^2)^(3/2:ℝ))⁻¹ + F.Psi N x v/(scRf N*(scRf N^2+‖x‖^2))

theorem cur_mult_row_eq {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i k : Fin N) :
    curMultRow F N s (Z i) (Z k)=F.Lrow s Z i k := rfl

theorem cur_mult_row_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) :
    Measurable (Function.uncurry (curMultRow F N s)) := by
  let i : Fin N := ⟨0,by have := hF.two; omega⟩
  let k : Fin N := ⟨1,by have := hF.two; omega⟩
  have hik : i≠k := by intro h; have H := congrArg Fin.val h; simp [i,k] at H
  let Z := fun p : Phase×Phase=>fun j : Fin N=>if j=i then p.1 else p.2
  have hZ : Measurable Z := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases h : j=i
    · simpa [Z,h] using (measurable_fst : Measurable (Prod.fst : Phase×Phase→Phase))
    · simpa [Z,h] using (measurable_snd : Measurable (Prod.snd : Phase×Phase→Phase))
  have H := (xv_Lrow_meas s i k P Bs T pad Cf cf hF hP).comp hZ
  have he : (fun p=>F.Lrow s (Z p) i k)=Function.uncurry (curMultRow F N s) := by
    funext p
    rw [←cur_mult_row_eq]
    simp [Z,hik.symm,Function.uncurry]
  change Measurable (fun p=>F.Lrow s (Z p) i k) at H
  rwa [he] at H

/-- Mass of the bad multiplier factor under the physical reference
law, from the sharp geometric witness, not from a rough impulse cap. -/
theorem cur_mult_row_bad_mass {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hpad : scTau N≤pad/2) (hsmall : Cf*scTau N^2≤1/16)
    (hRτ : scRf N≤scTau N) (hGτ : 64*scRf N*GG N≤scTau N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0≤D)
    (hμ : μ≤ENNReal.ofReal D • markLaw F.E.f s) (z : Phase) :
    μ {z' | 1≤gz 2 N*curMultRow F N s z z'}≤
      ENNReal.ofReal ((Real.logb 2 (scTau N/scRf N)+2)*
        (216*D*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*512^4)*
        (scTau N*scRf N^2*GG N^4)) := by
  let i : Fin N := ⟨0,by have := hF.two; omega⟩
  let k : Fin N := ⟨1,by have := hF.two; omega⟩
  have hik : i≠k := by intro h; have H := congrArg Fin.val h; simp [i,k] at H
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from by have := hF.two; omega)
  refine (measure_mono ?_).trans (cur_mult_witness_mass s P Bs T pad Cf cf hF hpad hsmall hRτ hGτ μ D hD hμ z)
  intro z' hz'
  let Z : Config N := fun j=>if j=i then z else z'
  have hi : Z i=z := by simp [Z]
  have hk : Z k=z' := by simp [Z,hik.symm]
  have hh : 1≤gz 2 N*F.Lrow s Z i k := by rw [←cur_mult_row_eq,hi,hk]; exact hz'
  obtain ⟨t,ht,H⟩ := pth_mult_detect F s Z P Bs T pad Cf cf hF hP (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _) hsmall i k hh
  exact ⟨t,ht,by simpa [Pred.rel,Pred.path,hi,hk] using H⟩

end ChaosF.Proofs
