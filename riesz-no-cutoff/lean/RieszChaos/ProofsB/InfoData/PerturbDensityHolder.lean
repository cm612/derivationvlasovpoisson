module
public import RieszChaos.ProofsB.InfoData.PerturbFieldJets

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Moving all x derivatives to the density also preserves its
top weighted Hölder estimate, uniformly in x and y. -/
theorem w1_weighted_density_holder (r : ℕ) {f : Phase → ℝ} {A H : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hf : ContDiff ℝ r f)
    (hb : ∀ j ≤ r, ∀ z,japaneseBracket z^10*‖iteratedFDeriv ℝ j f z‖≤A)
    (hh : ∀ z z' : Phase,‖z-z'‖≤1 →
      ‖iteratedFDeriv ℝ r f z-iteratedFDeriv ℝ r f z'‖≤
        H*‖z-z'‖^(1/2:ℝ)*(japaneseBracket z^10)⁻¹) :
    ∀ x y : Pos,
      ‖iteratedFDeriv ℝ r (fun x : Pos=>∫ v : Pos,f (x,v)) x -
        iteratedFDeriv ℝ r (fun x : Pos=>∫ v : Pos,f (x,v)) y‖ ≤
        (256*(H+2*A)*(∫ v : Pos,w1PosWeight v))*‖x-y‖^(1/2:ℝ) := by
  let I := ∫ v : Pos,w1PosWeight v
  have hI : 0 ≤ I := integral_nonneg w1_pos_weight_nonneg
  let Q : ContinuousMultilinearMap ℝ (fun _ : Fin r=>Phase) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin r=>Pos) ℝ := ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin r=>(ContinuousLinearMap.inl ℝ Pos Pos : Pos→L[ℝ] Phase))
  have hQ : ‖Q‖ ≤ 1 := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℝ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
  have he (x v : Pos) :
      iteratedFDeriv ℝ r (fun q=>f (q,v)) x = Q (iteratedFDeriv ℝ r f (x,v)) :=
    partial_eq hf le_rfl v x
  have hm (j : ℕ) (hj : j≤r) (x : Pos) :
      AEStronglyMeasurable (fun v : Pos=>iteratedFDeriv ℝ j (fun q=>f (q,v)) x) volume := by
    have hc := (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun v : Pos=>(x,v)))
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(ContinuousLinearMap.inl ℝ Pos Pos : Pos→L[ℝ] Phase))).continuous.comp hc
    exact (hcl.congr fun v=>(partial_eq hf hj v x).symm).aestronglyMeasurable
  have hbound (j : ℕ) (hj : j≤r) (x v : Pos) :
      ‖iteratedFDeriv ℝ j (fun q=>f (q,v)) x‖≤256*A*w1PosWeight v := by
    have h := hb j hj (x,v)
    have hh' : ‖iteratedFDeriv ℝ j f (x,v)‖≤A*(japaneseBracket ((x,v):Phase)^10)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm]
      exact h
    refine (partial_norm_le hf hj v x).trans (hh'.trans ?_)
    calc
      _ ≤ A*(256*w1PosWeight x*w1PosWeight v) :=
        mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hA
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (w1_pos_weight_le_one x)
          (mul_nonneg (show 0≤256*A by positivity) (w1_pos_weight_nonneg v))
        nlinarith only [h]
  obtain ⟨_,hformula⟩ := contDiffOn_integral_of_dom (U:=(Set.univ:Set Pos)) isOpen_univ
    (F:=fun x v=>f (x,v)) (n:=r)
    (ae_of_all _ fun v=>(hf.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
    (fun j hj x _=>hm j hj x)
    (fun j hj=>⟨fun v=>256*A*w1PosWeight v,w1_pos_weight_integrable.const_mul _,
      ae_of_all _ fun v x _=>hbound j hj x v⟩)
  have hint (x : Pos) : Integrable (fun v : Pos=>iteratedFDeriv ℝ r (fun q=>f (q,v)) x) :=
    (w1_pos_weight_integrable.const_mul (256*A)).mono' (hm r le_rfl x)
      (ae_of_all _ fun v=>hbound r le_rfl x v)
  let C := 256*(H+2*A)*I
  intro x y
  have hdist (v : Pos) : ‖((x,v):Phase)-((y,v):Phase)‖=‖x-y‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg _)]
  have hloc (hxy : ‖x-y‖≤1) (v : Pos) :
      ‖iteratedFDeriv ℝ r (fun q=>f (q,v)) x-iteratedFDeriv ℝ r (fun q=>f (q,v)) y‖≤
        256*H*‖x-y‖^(1/2:ℝ)*w1PosWeight v := by
    rw [he,he,←map_sub]
    refine ((Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)).trans ?_
    have h := hh (x,v) (y,v) (by rw [hdist]; exact hxy)
    rw [hdist] at h
    refine h.trans ?_
    have hp := (w1_phase_weight_product x v).trans (by
      have h := mul_le_mul_of_nonneg_right (w1_pos_weight_le_one x) (w1_pos_weight_nonneg v)
      nlinarith only [h] : 256*w1PosWeight x*w1PosWeight v ≤ 256*w1PosWeight v)
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
  have hfar (hxy : ¬‖x-y‖≤1) (v : Pos) :
      ‖iteratedFDeriv ℝ r (fun q=>f (q,v)) x-iteratedFDeriv ℝ r (fun q=>f (q,v)) y‖≤
        256*(2*A)*‖x-y‖^(1/2:ℝ)*w1PosWeight v := by
    have hpow := Real.one_le_rpow (le_of_not_ge hxy) (show (0:ℝ)≤1/2 by norm_num)
    exact (norm_sub_le _ _).trans ((add_le_add (hbound r le_rfl x v) (hbound r le_rfl y v)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity : 0≤256*(2*A)) (w1_pos_weight_nonneg v))]))
  have hdom (v : Pos) :
      ‖iteratedFDeriv ℝ r (fun q=>f (q,v)) x-iteratedFDeriv ℝ r (fun q=>f (q,v)) y‖≤
        256*(H+2*A)*‖x-y‖^(1/2:ℝ)*w1PosWeight v := by
    by_cases hxy : ‖x-y‖≤1
    · exact (hloc hxy v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : H≤H+2*A) (by norm_num))
        (Real.rpow_nonneg (norm_nonneg (x-y)) (1/2))) (w1_pos_weight_nonneg v))
    · exact (hfar hxy v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : 2*A≤H+2*A) (by norm_num))
        (Real.rpow_nonneg (norm_nonneg (x-y)) (1/2))) (w1_pos_weight_nonneg v))
  rw [hformula r le_rfl x (mem_univ _),hformula r le_rfl y (mem_univ _),←integral_sub (hint x) (hint y)]
  calc
    _ ≤ ∫ v : Pos,‖iteratedFDeriv ℝ r (fun q=>f (q,v)) x-iteratedFDeriv ℝ r (fun q=>f (q,v)) y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos,256*(H+2*A)*‖x-y‖^(1/2:ℝ)*w1PosWeight v := integral_mono
      ((hint x).sub (hint y)).norm (w1_pos_weight_integrable.const_mul _) hdom
    _ = _ := by rw [integral_const_mul]; ring

end RieszChaos.ProofsB
