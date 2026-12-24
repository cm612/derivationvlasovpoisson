module

public import ChaosF.MathlibImports

@[expose] public section

namespace ChaosF.Proofs
open Set Metric
open scoped BigOperators

private theorem fp_sum_size {j : ℕ} (p : OrderedFinpartition j) :
    ∑ a : Fin p.length, p.partSize a=j := by
  simpa using p.sum_sigma_eq_sum (fun _ : Fin j=> (1:ℕ))

theorem fp_prod_scale {j : ℕ} (p : OrderedFinpartition j) {R D : ℝ} (hR : 0<R) :
    ∏ a : Fin p.length, (D*R^((1:ℝ)-p.partSize a)) =
      D^p.length * R^((p.length:ℝ)-j) := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Real.rpow_sum_of_pos hR]
  congr 1
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←Nat.cast_sum,fp_sum_size]

/-- Derivative bound for outer jets at a point, with the useful gain at every positive order. -/
theorem scaled_outer_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (Cs : ℕ → ℝ) (c : ℝ) (hc : 0<c)
    (R H : ℝ) (hR : 0<R) (hRH : R ≤ H) (K : E → F)
    (hK : ∀ r ≤ j,∀ z,‖iteratedFDeriv ℝ r K z‖ ≤ Cs r * (R+‖z‖)^(-(2:ℝ)-r))
    (z : E) (hz : c*H ≤ R+‖z‖) :
    ∀ r, 1 ≤ r → r ≤ j → 
      ‖iteratedFDeriv ℝ r K z‖  ≤ 
        (∑ s ∈ Finset.range (j+1), |Cs s| *c^(-(2:ℝ)-s)) * R^((1:ℝ)-r)*H^(-(3:ℝ)) := by
  intro r hr hrj
  have hH : 0<H := hR.trans_le hRH
  have hh : 0<c*H := by positivity
  let B := ∑ s ∈ Finset.range (j+1), |Cs s| *c^(-(2:ℝ)-s)
  have hB : |Cs r| *c^(-(2:ℝ)-r) ≤ B :=
    Finset.single_le_sum (f:=fun s=>|Cs s| *c^(-(2:ℝ)-s)) (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (R+‖z‖)^(-(2:ℝ)-r) ≤ (c*H)^(-(2:ℝ)-r) :=
    Real.rpow_le_rpow_of_nonpos hh hz (by linarith)
  have hpow : H^((1:ℝ)-r) ≤ R^((1:ℝ)-r) :=
    Real.rpow_le_rpow_of_nonpos hR hRH (by linarith)
  calc
    _  ≤  Cs r*(R+‖z‖)^(-(2:ℝ)-r) := hK r hrj z
    _  ≤  |Cs r| *(c*H)^(-(2:ℝ)-r) := by gcongr; exact le_abs_self _
    _ = (|Cs r| *c^(-(2:ℝ)-r))*H^((1:ℝ)-r)*H^(-(3:ℝ)) := by
      rw [Real.mul_rpow hc.le hH.le,←mul_assoc,show (-(2:ℝ)-(r:ℝ))=((1:ℝ)-r)+(-3) by ring,Real.rpow_add hH]
      ring
    _  ≤  _ := by gcongr

theorem faa_di_bruno_scaling_proof {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (hj : 1  ≤  j) (Cs : ℕ  →  ℝ) (A c : ℝ) (hA : 0  ≤  A)
    (hc : 0 < c) :
    ∃ C : ℝ, 0  ≤  C ∧ ∀ (R : ℝ), 0 < R  →  ∀ (K : E  →  F), ContDiff ℝ j K  → 
      (∀ r  ≤  j, ∀ z, ‖iteratedFDeriv ℝ r K z‖  ≤  Cs r * (R + ‖z‖) ^ (-(2 : ℝ) - r))  → 
      ∀ (xh X : E) (w : E  →  E), ContDiffOn ℝ j w (ball xh (3 * R))  → 
        (∀ x  ∈  ball xh (3 * R), ‖fderivWithin ℝ w (ball xh (3 * R)) x‖  ≤  1 / 2)  → 
        (∀ a, 2  ≤  a  →  a  ≤  j  →  ∀ x  ∈  ball xh (3 * R),
          ‖iteratedFDerivWithin ℝ a w (ball xh (3 * R)) x‖  ≤  A * R ^ ((1 : ℝ) - a))  → 
        (∀ x  ∈  ball xh (3 * R), c * (R + ‖xh - X‖)  ≤  R + ‖x + w x - X‖)  → 
        ∀ x  ∈  ball xh (3 * R),
          ‖iteratedFDerivWithin ℝ j (fun y => K (y + w y - X)) (ball xh (3 * R)) x‖  ≤ 
            C * R ^ ((1 : ℝ) - j) * (R + ‖xh - X‖) ^ (-(3 : ℝ)) := by
  classical
  let B := ∑ r ∈ Finset.range (j+1), |Cs r| *c^(-(2:ℝ)-r)
  let D := max 2 A
  have hB : 0 ≤ B := by positivity
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨(Fintype.card (OrderedFinpartition j):ℝ)*B*D^j,by positivity,?_⟩
  intro R hR K hK hKb xh X w hw hw1 hw2 hscale x hx
  let S := ball xh (3*R)
  let f := fun y=>y+w y-X
  let H := R+‖xh-X‖
  have hH : 0<H := by positivity
  have hRH : R ≤ H := by unfold H; linarith [norm_nonneg (xh-X)]
  have hu : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn
  have hfc : ContDiffOn ℝ j f S := (contDiff_id.contDiffOn.add hw).sub contDiff_const.contDiffOn
  have houter (r : ℕ) (hr : 1 ≤ r) (hrj : r ≤ j) : ‖iteratedFDeriv ℝ r K (f x)‖ ≤ B*R^((1:ℝ)-r)*H^(-(3:ℝ)) :=
    scaled_outer_bound j Cs c hc R H hR hRH K hKb _ (hscale x hx) r hr hrj
  have hinner (r : ℕ) (hr : 1 ≤ r) (hrj : r ≤ j) :
      ‖iteratedFDerivWithin ℝ r f S x‖  ≤  D*R^((1:ℝ)-r) := by
    by_cases h : r=1
    · subst r
      rw [norm_iteratedFDerivWithin_one f (hu x hx)]
      have hdf := ((hasFDerivWithinAt_id x S).add ((hw.differentiableOn (by exact_mod_cast (by omega : j≠0)) x hx).hasFDerivWithinAt)).sub (hasFDerivWithinAt_const X x S)
      have heq := hdf.fderivWithin (hu x hx)
      change fderivWithin ℝ f S x = _ at heq
      rw [heq]
      simp only [sub_zero,Nat.cast_one,sub_self,Real.rpow_zero,mul_one]
      exact (norm_add_le _ _).trans (by
        have h := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=E)
        have hh := hw1 x hx
        have hDD : (2:ℝ) ≤ D := le_max_left _ _
        linarith)
    · have hr2 : 2 ≤ r := by omega
      have hwd : ContDiffWithinAt ℝ r w S x := (hw.of_le (by exact_mod_cast hrj)) x hx
      have hid : iteratedFDerivWithin ℝ r (id : E → E) S x=0 := by
        rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
        rw [hk,iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply,fderiv_id,iteratedFDeriv_const_of_ne (by omega : k≠0),Pi.zero_apply,map_zero]
      have hf' : iteratedFDerivWithin ℝ r f S x = iteratedFDerivWithin ℝ r w S x := by
        change iteratedFDerivWithin ℝ r (fun y=> id y+w y-X) S x = _
        rw [fun_iteratedFDerivWithin_sub_apply (contDiff_id.contDiffWithinAt.add hwd) contDiff_const.contDiffWithinAt hu hx,
          fun_iteratedFDerivWithin_add_apply contDiff_id.contDiffWithinAt hwd hu hx, hid,iteratedFDerivWithin_const_of_ne (by omega)]
        simp
      rw [hf']
      exact (hw2 r hr2 hrj x hx).trans (by gcongr; exact le_max_right _ _)
  have heq : iteratedFDerivWithin ℝ j (K ∘ f) S x =
      (ftaylorSeriesWithin ℝ K univ (f x)).taylorComp (ftaylorSeriesWithin ℝ f S x) j :=
    iteratedFDerivWithin_comp hK.contDiffWithinAt (hfc x hx) uniqueDiffOn_univ hu hx (mapsTo_univ _ _) le_rfl
  change ‖iteratedFDerivWithin ℝ j (K ∘ f) S x‖  ≤  _
  rw [heq]
  unfold FormalMultilinearSeries.taylorComp
  apply (norm_sum_le _ _).trans
  calc
    _  ≤  ∑ p : OrderedFinpartition j, B*D^j*R^((1:ℝ)-j)*H^(-(3:ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      have hp1 := p.length_pos (by omega : 0<j)
      have hp2 := p.length_le
      have hrp : 1 ≤ p.length := hp1
      have hprod : (∏ i : Fin p.length, ‖iteratedFDerivWithin ℝ (p.partSize i) f S x‖) ≤ 
          D^p.length * R^((p.length:ℝ)-j) := by
        rw [←fp_prod_scale p hR]
        exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>hinner _ (p.partSize_pos i) (p.partSize_le i))
      calc
        _  ≤  ‖iteratedFDeriv ℝ p.length K (f x)‖ * ∏ i : Fin p.length, ‖iteratedFDerivWithin ℝ (p.partSize i) f S x‖ := by
          simpa [FormalMultilinearSeries.compAlongOrderedFinpartition,ftaylorSeriesWithin,iteratedFDerivWithin_univ] using
            p.norm_compAlongOrderedFinpartition_le ((ftaylorSeriesWithin ℝ K univ (f x)) p.length)
              (fun i=>(ftaylorSeriesWithin ℝ f S x) (p.partSize i))
        _  ≤  (B*R^((1:ℝ)-p.length)*H^(-(3:ℝ)))*(D^p.length*R^((p.length:ℝ)-j)) := by
          gcongr
          exact houter _ hrp hp2
        _ = B*D^p.length*R^((1:ℝ)-j)*H^(-(3:ℝ)) := by
          calc
            _ = B*D^p.length*(R^((1:ℝ)-p.length)*R^((p.length:ℝ)-j))*H^(-(3:ℝ)) := by ring
            _ = _ := by rw [←Real.rpow_add hR]; congr 2 <;> ring
        _  ≤  _ := by gcongr
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

end ChaosF.Proofs
