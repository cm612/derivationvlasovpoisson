module
public import ChaosF.Section4.Proofs.RatioPrefix
public import ChaosF.Section4.Proofs.RatioBootstrap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter
set_option backward.isDefEq.respectTransparency false

theorem ratio_oriented_bootstrap {ι : Type*} (S : Finset ι) (a b : ℝ) (hab : a≤b)
    (back : Bool) (R : ι → ℝ → ℝ) (hcont : ∀ i∈S, ContinuousOn (R i) (Icc a b))
    (hstart : ∀ i∈S,R i (if back then b else a)=0)
    (himprove : ∀ t∈Icc a b,(∀ u∈uIcc (if back then b else a) t,∀ i∈S,R i u≤1/2) →
      ∀ i∈S,R i t<1/2) :
    ∀ t∈Icc a b,∀ i∈S,R i t≤1/2 := by
  cases back
  · simp only [Bool.false_eq_true,ite_false] at hstart himprove
    apply ratio_finite_bootstrap S a b hab R hcont hstart
    intro t ht hpre
    apply himprove t ht
    rwa [uIcc_of_le ht.1]
  · simp only [ite_true] at hstart himprove
    let R' := fun i (u : ℝ) => R i (-u)
    have hcont' (i : ι) (hi : i∈S) : ContinuousOn (R' i) (Icc (-b) (-a)) :=
      (hcont i hi).comp continuous_neg.continuousOn (fun u hu => ⟨by linarith [hu.2],by linarith [hu.1]⟩)
    have hstart' (i : ι) (hi : i∈S) : R' i (-b)=0 := by simpa [R'] using hstart i hi
    have himprove' (v : ℝ) (hv : v∈Icc (-b) (-a))
        (hp : ∀ u∈Icc (-b) v,∀ i∈S,R' i u≤1/2) :
        ∀ i∈S,R' i v<1/2 := by
      have hv' : -v∈Icc a b := ⟨by linarith [hv.2],by linarith [hv.1]⟩
      apply himprove (-v) hv'
      intro u hu i hi
      rw [uIcc_of_ge hv'.2] at hu
      have h := hp (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩ i hi
      simpa [R'] using h
    intro t ht i hi
    simpa [R'] using ratio_finite_bootstrap S (-b) (-a) (by linarith) R' hcont' hstart' himprove' (-t)
      ⟨by linarith [ht.2],by linarith [ht.1]⟩ i hi

/-- Simultaneous continuation for the relative trajectories. The improvement
is required on every near pair, not merely on the eventual target. -/
theorem ratio_all_half {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (he : 0<E.ε N) (S : Finset (Fin N)) (back : Bool)
    (himprove : ∀ t∈Icc I.a I.b, ratioHalf I E Z S back t →
      ∀ i∈S,∀ j∈S,i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
      ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖ <
        ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) t/2) :
    ∀ t∈Icc I.a I.b, ratioHalf I E Z S back t := by
  classical
  let P := (S.product S).filter (fun ij => ij.1≠ij.2 ∧
    I.near E back (Z (I.from' back) ij.1) (Z (I.from' back) ij.2))
  let X := fun (ij : Fin N × Fin N) v =>
    ((Z v ij.1).1-(Z v ij.2).1)-((I.ref E Z back v ij.1).1-(I.ref E Z back v ij.2).1)
  let ρ := fun (ij : Fin N × Fin N) => ratioRho I E back (Z (I.from' back) ij.1) (Z (I.from' back) ij.2)
  let R := fun ij v => ‖X ij v‖/ρ ij v
  have hρ (ij : Fin N × Fin N) v : 0<ρ ij v := he.trans_le (le_max_left _ _)
  have hZc := continuous_iff_continuousAt.mpr fun v => (hZ.2 v).continuousAt
  have hX (ij : Fin N × Fin N) : ContinuousOn (X ij) (Icc I.a I.b) :=
    (((continuous_fst.comp ((continuous_apply ij.1).comp hZc)).sub
       (continuous_fst.comp ((continuous_apply ij.2).comp hZc))).continuousOn).sub
      ((miss_ref_cont I E Z hE ht back ij.1).fst.sub (miss_ref_cont I E Z hE ht back ij.2).fst)
  have hR (ij : Fin N × Fin N) (_ : ij∈P) : ContinuousOn (R ij) (Icc I.a I.b) := by
    apply (hX ij).norm.div _ (fun v _ => (hρ ij v).ne')
    exact continuousOn_const.sup' ((ratio_path_cont I E hE ht back _).fst.sub (ratio_path_cont I E hE ht back _).fst).norm
  have hself (i : Fin N) : I.ref E Z back (I.from' back) i = Z (I.from' back) i :=
    hE.flow.self _ (miss_padded hE ht (miss_from_mem ht back)) _
  have hstart (ij : Fin N × Fin N) (_ : ij∈P) : R ij (I.from' back)=0 := by
    simp [R,X,hself]
  have himp (t : ℝ) (ht₁ : t∈Icc I.a I.b)
      (hp : ∀ u∈uIcc (I.from' back) t,∀ ij∈P,R ij u≤1/2) :
      ∀ ij∈P,R ij t<1/2 := by
    have hhalf : ratioHalf I E Z S back t := by
      intro v hv i hi j hj hij hn
      have hm : (i,j)∈P := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij,hn⟩
      have hh := (div_le_iff₀ (hρ (i,j) v)).mp (hp v hv (i,j) hm)
      change ‖X (i,j) v‖ ≤ ρ (i,j) v/2
      linarith
    intro ij hij
    obtain ⟨hm,hne,hn⟩ := mem_filter.mp hij
    have hh := himprove t ht₁ hhalf ij.1 (mem_product.mp hm).1 ij.2 (mem_product.mp hm).2 hne hn
    apply (div_lt_iff₀ (hρ ij t)).2
    change ‖X ij t‖ < 1/2*ρ ij t
    change ‖X ij t‖ < ρ ij t/2 at hh
    linarith
  have hb := ratio_oriented_bootstrap P I.a I.b ht.order back R hR (by simpa only [Step.from'] using hstart)
      (by simpa only [Step.from'] using himp)
  intro t ht₁ v hv i hi j hj hij hn
  have hm : (i,j)∈P := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij,hn⟩
  have hh := (div_le_iff₀ (hρ (i,j) v)).mp (hb v ((uIcc_subset_Icc (miss_from_mem ht back) ht₁) hv) (i,j) hm)
  change ‖X (i,j) v‖ ≤ ρ (i,j) v/2
  linarith
end ChaosF.Proofs
