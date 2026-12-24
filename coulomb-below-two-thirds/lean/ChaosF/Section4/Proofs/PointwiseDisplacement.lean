module
public import ChaosF.Section4.Proofs.PointwisePairCosts
public import ChaosF.Section4.Proofs.PointwiseDuhamel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Bound the prefix displacement by h times the full absolute
impulse, in either time direction. -/
theorem pointwise_prefix_displacement (a b h : ℝ) (hab : a≤b) (hh : 0<h) (hlen : b-a≤h)
    (back : Bool) (t : ℝ) (ht : t∈Icc a b) (F : ℝ→Pos) (hF : ContinuousOn F (Icc a b)) :
    ‖∫ u in (if back then b else a)..t,(t-u) • F u‖≤h*∫ u in a..b,‖F u‖ := by
  let s := if back then b else a
  have hs : s∈Icc a b := by cases back <;> simp [s,hab]
  have hsub : uIcc s t⊆Icc a b := uIcc_subset_Icc hs ht
  have hsub' : uIoc s t⊆Ioc a b := by
    intro u hu
    have hu' := uIoc_subset_uIcc hu
    have h1 := hsub hu'
    rw [uIoc] at hu
    exact ⟨(le_min hs.1 ht.1).trans_lt hu.1,h1.2⟩
  have hw (u : ℝ) (hu : u∈Icc a b) : |t-u|≤h := abs_le.mpr ⟨by linarith [ht.1,ht.2,hu.1,hu.2],by linarith [ht.1,ht.2,hu.1,hu.2]⟩
  have hF' : ContinuousOn (fun u=>(t-u) • F u) (Icc a b) := (show Continuous (fun u : ℝ=>t-u) by fun_prop).continuousOn.smul hF
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [intervalIntegral.integral_of_le hab,←integral_const_mul]
  calc
    _ ≤ ∫ u in Ioc a b,‖(t-u) • F u‖ := setIntegral_mono_set (hF'.norm.intervalIntegrable_of_Icc hab).1
      (ae_of_all _ fun u=>norm_nonneg _) (Filter.Eventually.of_forall hsub')
    _ ≤ _ := by
      have h1 : IntegrableOn (fun u=>‖(t-u) • F u‖) (Ioc a b) := (hF'.norm.intervalIntegrable_of_Icc hab).1
      have h2 : IntegrableOn (fun u=>h*‖F u‖) (Ioc a b) := ((hF.norm.intervalIntegrable_of_Icc hab).const_mul h).1
      refine setIntegral_mono_on h1 h2 measurableSet_Ioc ?_
      intro u hu
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hw u (Ioc_subset_Icc_self hu)) (norm_nonneg _)

/-- The reference exterior row on the frozen source list is bounded
by the all-source row supplied in the contact list. -/
theorem pointwise_Bker_row {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (S₀ : Finset (Fin N)) (δ Λ : ℝ) (m₁ : ℕ)
    (hList : I.IsContactList E Z δ Λ m₁ S₀) (back : Bool) (i : Fin N) (hi : i∈S₀) :
    ∑ j∈S₀.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)≤Λ*(charge N/I.d^3) := by
  let f := fun j t=>charge N/max I.d ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖^3
  have hfc (j : Fin N) : ContinuousOn (f j) (Icc I.a I.b) :=
    continuousOn_const.div (((show ContinuousOn (fun _ : ℝ=>I.d) (Icc I.a I.b) from continuousOn_const).sup'
      (((pointwise_mark_cont hE I ht Z hZ back i).2.fst.sub (pointwise_mark_cont hE I ht Z hZ back j).2.fst).norm)).pow 3)
      (fun _ _=>pow_ne_zero _ (hd.trans_le (le_max_left _ _)).ne')
  have he (j : Fin N) : I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)=I.h⁻¹*(∫ t in I.a..I.b,f j t) := by
    unfold Step.Bker f
    simp only [Step.path,Step.ref,Env.bar,div_eq_mul_inv,intervalIntegral.integral_const_mul]; ring
  calc
    _ ≤ ∑ j∈univ.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) := sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase i (subset_univ _)) (fun j _ _=>pointwise_Bker_nonneg I ht hh hd back _ _)
    _ = I.h⁻¹*(∫ t in I.a..I.b,∑ j∈univ.erase i,f j t) := by
      simp_rw [he]
      rw [←mul_sum,intervalIntegral.integral_finsetSum (fun j _=>(hfc j).intervalIntegrable_of_Icc ht.order)]
    _ ≤ I.h⁻¹*(Λ*(I.h*charge N/I.d^3)) := mul_le_mul_of_nonneg_left ((hList.rows i hi).2 back) (inv_nonneg.mpr hh.le)
    _ = _ := by field_simp

/-- Uniform exterior displacement once a target passes the reference
impulse test and its missed-source impulse is small. The source
list in the interior comparison is not changed. -/
theorem pointwise_exterior_displacement {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (hN : 2≤N) (I : Step N) (ht : I.InTime E.T) (hI : I.Inner)
    (hh : 0<I.h) (hd : 0<I.d) (hε : 0<E.ε N) (hed : E.ε N≤I.d/4)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Z : ℝ→Config N) (hZ : E.Solution Z)
    (S₀ : Finset (Fin N)) (Λ C D : ℝ) (hΛ : 0≤Λ) (hC : 0≤C) (hD : 0≤D) (m₁ : ℕ)
    (hList : I.IsContactList E Z (Step.regErr Λ N) Λ m₁ S₀)
    (hδ : Step.regErr Λ N≤I.d/8)
    (hSec : ∀ x y : Pos,‖x-y‖≤I.d/4 →
      ‖outForce χ E.ζ (E.ε N) I.d x-outForce χ E.ζ (E.ε N) I.d y‖≤C*((max I.d ‖y‖)^3)⁻¹*‖x-y‖)
    (back : Bool) (i : Fin N) (hi : i∈S₀)
    (hMiss : I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i≤I.h*(charge N/I.d^2+I.h))
    (hRef : ∀ t∈Icc I.a I.b,‖impulseVec I.h (I.from' back) t
      (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ i)‖≤D*(I.h*a0 I.d N))
    (t : ℝ) (ht' : t∈Icc I.a I.b) :
    ‖∫ u in (I.from' back)..t,(t-u) • (∑ k∈univ.erase i,charge N • outForce χ E.ζ (E.ε N) I.d ((Z u i).1-(Z u k).1) -
      ChaosF.E E.f u (I.ref E Z back u i).1)‖≤I.h^2*((1+D+2*C*Λ^2)*S4.aOne N) := by
  let K := outForce χ E.ζ (E.ε N) I.d
  let P := fun j u=>charge N • K ((Z u i).1-(Z u j).1)
  let R := fun j u=>charge N • K ((I.ref E Z back u i).1-(I.ref E Z back u j).1)
  let F := fun u=>ChaosF.E E.f u (I.ref E Z back u i).1
  let G := fun u=>outRow K E.f u (I.ref E Z back u) univ i
  let H := fun u=>∑ j∈univ.erase i,(P j u-R j u)
  let δ := Step.regErr Λ N
  have hδn : 0≤δ := by unfold δ Step.regErr scH scds powScale; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  have hK : Continuous K := by
    unfold K outForce radialForce
    have hc := pointwise_core_cont hE.cut hε
    exact hc.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const (I.d/4))).smul hc)
  have hcP (j : Fin N) : ContinuousOn (P j) (Icc I.a I.b) := (show ContinuousOn (fun _ : ℝ=>charge N) (Icc I.a I.b) from continuousOn_const).smul (hK.comp_continuousOn
    ((pointwise_mark_cont hE I ht Z hZ back i).1.fst.sub (pointwise_mark_cont hE I ht Z hZ back j).1.fst))
  have hcR (j : Fin N) : ContinuousOn (R j) (Icc I.a I.b) := (show ContinuousOn (fun _ : ℝ=>charge N) (Icc I.a I.b) from continuousOn_const).smul (hK.comp_continuousOn
    ((pointwise_mark_cont hE I ht Z hZ back i).2.fst.sub (pointwise_mark_cont hE I ht Z hZ back j).2.fst))
  have hcF := pointwise_field_cont hE I ht back Z i
  have hNreal : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN' : (N:ℝ)-1≠0 := ne_of_gt (sub_pos.mpr hNreal)
  have hG (u : ℝ) : G u=∑ j∈univ.erase i,R j u-(F u) := by
    unfold G outRow
    rw [sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub (by omega : 1≤N),Nat.cast_one,smul_smul,mul_inv_cancel₀ hN',one_smul]
  have hcG : ContinuousOn G (Icc I.a I.b) := by
    apply ((continuousOn_finsetSum _ (fun j _=>hcR j)).sub hcF).congr
    intro u _; exact hG u
  have hcH : ContinuousOn H (Icc I.a I.b) := continuousOn_finsetSum _ (fun j _=>(hcP j).sub (hcR j))
  have hs : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',ht.order]
  have hsub : uIcc (I.from' back) t⊆Icc I.a I.b := uIcc_subset_Icc hs ht'
  have hlin : (∫ u in (I.from' back)..t,(t-u) • (∑ j∈univ.erase i,P j u-F u))=
    (∫ u in (I.from' back)..t,(t-u) • G u)+(∫ u in (I.from' back)..t,(t-u) • H u) := by
    have hc : Continuous (fun u : ℝ=>t-u) := by fun_prop
    have hIG : IntervalIntegrable (fun u=>(t-u) • G u) volume (I.from' back) t := (hc.continuousOn.smul (hcG.mono hsub)).intervalIntegrable
    have hIH : IntervalIntegrable (fun u=>(t-u) • H u) volume (I.from' back) t := (hc.continuousOn.smul (hcH.mono hsub)).intervalIntegrable
    rw [←intervalIntegral.integral_add hIG hIH]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [←smul_add,hG u] -- the row identity
    unfold H
    rw [sum_sub_distrib]
    congr 1
    abel
  have hRefD : ‖∫ u in (I.from' back)..t,(t-u) • G u‖≤I.h*(D*(I.h*a0 I.d N)) := by
    have he : (∫ u in (I.from' back)..t,(t-u) • G u)=I.h • (impulseVec I.h (I.from' back) t G).1 := by
      unfold impulseVec
      rw [←intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro u _
      change (t-u) • G u=I.h • (((t-u)/I.h) • G u)
      rw [smul_smul]; congr 1; field_simp
    rw [he,norm_smul,Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hRef t ht')) hh.le
  have hInt : (∫ u in I.a..I.b,‖H u‖)≤∑ j∈univ.erase i,I.fdiff E Z K back i j := by
    calc
      _ ≤ ∫ u in I.a..I.b,∑ j∈univ.erase i,‖P j u-R j u‖ :=
        intervalIntegral.integral_mono_on ht.order (hcH.norm.intervalIntegrable_of_Icc ht.order)
          ((continuousOn_finsetSum _ (fun j _=>((hcP j).sub (hcR j)).norm)).intervalIntegrable_of_Icc ht.order)
          (fun _ _=>norm_sum_le _ _)
      _ = _ := by
        have hIj (j : Fin N) (_ : j∈univ.erase i) : IntervalIntegrable (fun u=>‖P j u-R j u‖) volume I.a I.b :=
          ((hcP j).sub (hcR j)).norm.intervalIntegrable_of_Icc ht.order
        rw [intervalIntegral.integral_finsetSum hIj]
        apply sum_congr rfl; intro j _
        unfold Step.fdiff
        apply intervalIntegral.integral_congr; intro u _
        unfold P R
        dsimp only
        rw [←smul_sub,norm_smul,Real.norm_of_nonneg hq]
  have hSecInt (j : Fin N) (hj : j∈S₀.erase i) :
      I.fdiff E Z K back i j≤(2*C*δ)*I.h*I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) := by
    apply pointwise_integral_secant hE I ht hh hd Z hZ back i j K hK
    intro u hu
    have he := pointwise_relative_move (E:=E) I Z back u i j
    have hdxy : ‖((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)‖≤2*δ :=
      he.trans ((add_le_add (hList.error i hi u hu back) (hList.error j (mem_erase.mp hj).2 u hu back)).trans_eq (by ring))
    have hsec := hSec _ _ (hdxy.trans (by linarith))
    refine hsec.trans ?_
    have h := mul_le_mul_of_nonneg_left hdxy (show 0≤C*((max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖)^3)⁻¹ by positivity)
    exact h.trans_eq (by ring)
  have hPart : univ.erase i=(S₀.erase i)∪(S₀ᶜ.erase i) := by ext j; by_cases hj : j∈S₀ <;> simp [hj]
  have hDis : Disjoint (S₀.erase i) (S₀ᶜ.erase i) := by
    exact disjoint_left.mpr fun j hj hk=>mem_compl.mp (mem_erase.mp hk).2 (mem_erase.mp hj).2
  have hAbs : (∑ j∈univ.erase i,I.fdiff E Z K back i j)≤(2*C*δ)*I.h*(Λ*(charge N/I.d^3))+I.h*(charge N/I.d^2+I.h) := by
    rw [hPart,sum_union hDis]
    apply add_le_add _ hMiss
    refine (sum_le_sum hSecInt).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (pointwise_Bker_row hE I ht hh hd Z hZ S₀ δ Λ m₁ hList back i hi) (by positivity)
  change ‖∫ u in (I.from' back)..t,(t-u) • (∑ j∈univ.erase i,P j u-F u)‖≤_
  rw [hlin]
  have hHD := pointwise_prefix_displacement I.a I.b I.h ht.order hh ht.length back t ht' H hcH
  have hbound := (norm_add_le _ _).trans (add_le_add hRefD (hHD.trans (mul_le_mul_of_nonneg_left (hInt.trans hAbs) hh.le)))
  refine hbound.trans ?_
  have hA : 0≤a0 I.d N := by unfold a0 scD likelihoodScale; positivity
  have hA1 : 0≤S4.aOne N := by unfold S4.aOne a0 scD scH scd scds powScale likelihoodScale; positivity
  have hsc : 0≤scds N := by unfold scds powScale; positivity
  unfold δ Step.regErr
  rw [hI.1,hI.2] at *
  unfold S4.aOne
  have h0 : 0≤a0 (scd N) N-(charge N/scd N^2) := by unfold a0; rw [add_sub_cancel_right]; unfold scD likelihoodScale; positivity
  let x := scH N
  let y := a0 (scd N) N
  let z := scH N*(charge N/scd N^3)*(scH N+scds N)
  have hx : 0≤x := hh.le
  have hy : 0≤y := hA
  have hz : 0≤z := by unfold z; positivity
  have hCΛ : 0≤2*C*Λ^2 := by positivity
  have he₁ : 0≤(scH N)^2*(a0 (scd N) N-charge N/scd N^2) := mul_nonneg (sq_nonneg _) h0
  have he₂ : 0≤(D+2*C*Λ^2)*x := mul_nonneg (add_nonneg hD hCΛ) hx
  have he₃ : 0≤(2*C*Λ^2)*y := mul_nonneg hCΛ hy
  have he₄ : 0≤(1+D)*z := mul_nonneg (by positivity) hz
  have he₂' := mul_nonneg (sq_nonneg x) he₂
  have he₃' := mul_nonneg (sq_nonneg x) he₃
  have he₄' := mul_nonneg (sq_nonneg x) he₄
  unfold x y z at *
  nlinarith only [he₁,he₂',he₃',he₄']

end ChaosF.Proofs
