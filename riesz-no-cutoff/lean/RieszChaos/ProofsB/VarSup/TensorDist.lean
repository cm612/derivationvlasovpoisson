module

public import RieszChaos.Information.PosteriorMeasure
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- A finite product retains strict positivity, integrability and unit mass. -/
theorem varSup_product_prob (N : ℕ) {f : Phase → ℝ}
    (hf : IsPositiveProbabilityDensity f) (_hm : Measurable f) :
    (∀ Z : Config N, 0 < productDensity f Z) ∧
    Integrable (productDensity (N := N) f) ∧ (∫ Z : Config N, productDensity f Z) = 1 := by
  unfold productDensity
  refine ⟨fun Z => Finset.prod_pos fun i _ => hf.positive (Z i), ?_, ?_⟩
  · exact Integrable.fintype_prod (fun _ : Fin N => hf.integrable)
  · rw [integral_fin_nat_prod_volume_eq_prod (fun _ : Fin N => f)]
    simp only [hf.integral_eq_one, Finset.prod_const_one]

theorem varSup_tensor_dist (N : ℕ) {f g : Phase → ℝ}
    (hf : IsPositiveProbabilityDensity f) (hg : IsPositiveProbabilityDensity g)
    (hm : Measurable f) (hn : Measurable g) :
    (∫ Z : Config N, |productDensity f Z - productDensity g Z|) ≤
      (N:ℝ) * ∫ z, |f z - g z| := by
  induction N with
  | zero => simp [productDensity]
  | succ n ih =>
    letI : SigmaFinite (volume : Measure (Config n)) := sigmaFinite_volume_config n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Phase) 0
    have he : MeasurePreserving e.symm
        ((volume : Measure Phase).prod (volume : Measure (Config n))) (volume : Measure (Config (n+1))) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure Phase)) 0).symm
    have hsplit (F : Phase → ℝ) (p : Phase × Config n) :
        productDensity F (e.symm p) = F p.1 * productDensity F p.2 := by
      rcases p with ⟨x,Z⟩
      simp [e, productDensity, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨hf₀,hfi,hf₁⟩ := varSup_product_prob n hf hm
    obtain ⟨_,hgi,_⟩ := varSup_product_prob n hg hn
    let ν := (volume : Measure Phase).prod (volume : Measure (Config n))
    have hi : Integrable (fun p : Phase × Config n =>
        |f p.1 * productDensity f p.2 - g p.1 * productDensity g p.2|) ν :=
      ((hf.integrable.mul_prod hfi).sub (hg.integrable.mul_prod hgi)).abs
    have hleft : Integrable (fun p : Phase × Config n =>
        |f p.1 - g p.1| * productDensity f p.2) ν :=
      (hf.integrable.sub hg.integrable).abs.mul_prod hfi
    have hright : Integrable (fun p : Phase × Config n =>
        g p.1 * |productDensity f p.2 - productDensity g p.2|) ν :=
      hg.integrable.mul_prod (hfi.sub hgi).abs
    calc
      _ = ∫ p : Phase × Config n, |productDensity f (e.symm p) - productDensity g (e.symm p)| ∂ν :=
        (he.integral_comp' (f := e.symm) (fun Z => |productDensity f Z - productDensity g Z|)).symm
      _ = ∫ p : Phase × Config n, |f p.1 * productDensity f p.2 - g p.1 * productDensity g p.2| ∂ν :=
        integral_congr_ae (ae_of_all _ fun p => by
          change |productDensity f (e.symm p) - productDensity g (e.symm p)| =
            |f p.1 * productDensity f p.2 - g p.1 * productDensity g p.2|
          rw [hsplit f p, hsplit g p])
      _ ≤ ∫ p : Phase × Config n, (|f p.1 - g p.1| * productDensity f p.2 +
          g p.1 * |productDensity f p.2 - productDensity g p.2|) ∂ν := by
        apply integral_mono hi (hleft.add hright)
        intro p
        change |f p.1 * productDensity f p.2 - g p.1 * productDensity g p.2| ≤
          |f p.1 - g p.1| * productDensity f p.2 + g p.1 * |productDensity f p.2 - productDensity g p.2|
        have heq : f p.1 * productDensity f p.2 - g p.1 * productDensity g p.2 =
            (f p.1 - g p.1) * productDensity f p.2 +
              g p.1 * (productDensity f p.2 - productDensity g p.2) := by ring
        rw [heq]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (hg.positive p.1), abs_of_pos (hf₀ p.2)]
      _ = (∫ z, |f z-g z|) + ∫ Z : Config n, |productDensity f Z - productDensity g Z| := by
        rw [integral_add hleft hright, show ν = volume.prod volume from rfl]
        rw [integral_prod_mul (μ := (volume : Measure Phase)) (ν := (volume : Measure (Config n)))
          (fun z => |f z-g z|) (productDensity f), hf₁, mul_one,
          integral_prod_mul (μ := (volume : Measure Phase)) (ν := (volume : Measure (Config n)))
            g (fun Z : Config n => |productDensity f Z - productDensity g Z|),
          hg.integral_eq_one, one_mul]
      _ ≤ (∫ z, |f z-g z|) + (n:ℝ) * ∫ z, |f z-g z| := add_le_add (le_refl _) ih
      _ = _ := by push_cast; ring

end RieszChaos.ProofsB
