module
public import ThermalChaos.Stop.Shared.Symmetry
public import ThermalChaos.Stop.Shared.Ball
public import ThermalChaos.Infra.OneSided.Centered

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem hKernel_meas_even (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0<a) (ha' : a<1/16) (N : ℕ) :
    Measurable (hKernel g a N) ∧ ∀ z,hKernel g a N (-z)=hKernel g a N z := by
  obtain ⟨hM,_,hEven,_⟩ := GreenProofs.ge_short_props g hg a ha ha'
  have hd := ballDistance_meas g
  have hj : Measurable (jKernel g N) := by unfold jKernel;fun_prop
  refine ⟨?_,?_⟩
  · unfold hKernel
    exact Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const (hM.sub hj)
  · intro z
    have hdist : distance g (-z) 0=distance g z 0 := by
      rw [GreenProofs.gf_symm g z 0]
      cases g <;> simp [distance]
    simp only [hKernel,hdist,hEven,jKernel]

theorem rowSum_meas_of (g : Geometry) (a : ℝ) (N : ℕ)
    (hK : Measurable (hKernel g a N)) (i : Fin N) :
    Measurable (fun X : Fin N→Position g=>rowSum g a X i) := by
  have hcoord (j : Fin N) : Measurable (fun X : Fin N→Position g=>(X j).val) :=
    measurable_subtype_coe.comp (measurable_pi_apply j)
  have hpair (j : Fin N) : Measurable (fun X : Fin N→Position g=>hKernel g a N ((X i).val-(X j).val)) :=
    hK.comp ((hcoord i).sub (hcoord j))
  unfold rowSum
  exact (Finset.measurable_sum (Finset.univ.filter (fun j : Fin N=>j≠i)) fun j _=>hpair j).const_mul _

theorem Bkernel_meas_any {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (H : α→α→ℝ) (hH : Measurable (Function.uncurry H)) (N : ℕ) :
    Measurable (Bkernel ν H N : (Fin N→α)→ℝ) := by
  have hr := OneSidedProofs.oa_rowMean_meas ν H hH
  have hc : Measurable (Function.uncurry (centered ν H)) := by
    exact ((hH.sub (hr.comp measurable_fst)).sub (hr.comp measurable_snd)).add measurable_const
  have hcpair (i j : Fin N) : Measurable (fun X : Fin N→α=>centered ν H (X i) (X j)) := by
    have hp : Measurable (fun X : Fin N→α=>(X i,X j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hc.comp hp
  unfold Bkernel
  exact (Finset.measurable_sum Finset.univ fun i _=>Finset.measurable_sum (Finset.Ioi i) fun j _=>hcpair i j).const_mul _

theorem Dval_meas_of (g : Geometry) (Cρ a : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hK : Measurable (hKernel g a N)) :
    Measurable (Dval g a ρ : (Fin N→Position g)→ℝ) := by
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let H := fun x y : Position g=>hKernel g a N (x.val-y.val)
  have hH : Measurable (Function.uncurry H) :=
    hK.comp ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))
  exact Bkernel_meas_any (mu g ρ) H hH N

theorem Pfun_meas_of (g : Geometry) (s : Sign) (β Cρ a : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hK : Measurable (hKernel g a N)) :
    Measurable (Pfun g s β a ρ : (Fin N→Position g)→ℝ) := by
  have hR : Measurable (Rval g a : (Fin N→Position g)→ℝ) := by
    unfold Rval
    exact Measurable.iSup (rowSum_meas_of g a N hK)
  have hD := Dval_meas_of g Cρ a ρ hρ N hK
  unfold Pfun
  exact Measurable.ite (measurableSet_le hR measurable_const) ((hD.const_mul _).exp) measurable_const

noncomputable def pairWeight (g : Geometry) (N : ℕ) (p : ℝ) (x y : Position g) : ℝ :=
  if distance g x.val y.val<q N then (q N/distance g x.val y.val)^p else 0

theorem pairWeight_nonneg (g : Geometry) (N : ℕ) (p : ℝ) (x y : Position g) :
    0≤pairWeight g N p x y := by
  unfold pairWeight
  split
  · have hd : 0≤distance g x.val y.val := by cases g <;> unfold distance <;> positivity
    unfold q
    positivity
  · exact le_rfl

theorem pairWeight_meas (g : Geometry) (N : ℕ) (p : ℝ) :
    Measurable (Function.uncurry (pairWeight g N p)) := by
  have he : (fun z : Position g×Position g=>distance g z.1.val z.2.val)=(fun z=>distance g (z.1.val-z.2.val) 0) := by funext z;cases g <;> simp [distance]
  have hd : Measurable (fun z : Position g×Position g=>distance g z.1.val z.2.val) := by
    rw [he]
    exact (ballDistance_meas g).comp ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))
  exact Measurable.ite (measurableSet_lt hd measurable_const) ((measurable_const.div hd).pow_const _) measurable_const

set_option maxHeartbeats 500000 in
theorem pairWeight_ball (g : Geometry) (hg : ValidGeometry g) (Cρ p : ℝ) (hp0 : 0≤p) (hp3 : p<3)
    (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ N≥2,∀ x : Position g,
      ∫⁻ y,ENNReal.ofReal (pairWeight g N p x y) ∂mu g ρ≤ENNReal.ofReal (C*(q N)^3) := by
  obtain ⟨C,hC,hb⟩ := ball_integral g hg Cρ hCρ p hp0 hp3
  refine ⟨C,hC,?_⟩
  intro ρ hρ N hN x
  have hq : 0<q N := by unfold q;positivity
  have hq2 : q N≤1/2 := by
    unfold q
    apply inv_le_of_inv_le₀ (by norm_num)
    norm_num
    exact_mod_cast hN
  let F := Set.indicator {y : Position g | distance g x.val y.val≤q N}
    (fun y=>ENNReal.ofReal (distance g x.val y.val^(-p)))
  have hF : Measurable F := by
    have he : (fun y : Position g=>distance g x.val y.val)=(fun y=>distance g (x.val-y.val) 0) := by funext y;cases g <;> simp [distance]
    have hd : Measurable (fun y : Position g=>distance g x.val y.val) := by
      rw [he]
      exact (ballDistance_meas g).comp (measurable_const.sub measurable_subtype_coe)
    exact (hd.pow_const _).ennreal_ofReal.indicator (measurableSet_le hd measurable_const)
  calc
    _≤∫⁻ y,ENNReal.ofReal ((q N)^p)*F y ∂mu g ρ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (pairWeight g N p x y)≤ENNReal.ofReal ((q N)^p)*F y
      unfold pairWeight
      by_cases h : distance g x.val y.val<q N
      · rw [if_pos h]
        have hd : 0≤distance g x.val y.val := by cases g <;> unfold distance <;> positivity
        change ENNReal.ofReal ((q N/distance g x.val y.val)^p)≤_
        rw [show F y=ENNReal.ofReal (distance g x.val y.val^(-p)) from indicator_of_mem h.le _]
        rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _),Real.div_rpow hq.le hd,Real.rpow_neg hd,div_eq_mul_inv]
      · rw [if_neg h,ENNReal.ofReal_zero]; exact zero_le
    _=ENNReal.ofReal ((q N)^p)*(∫⁻ y,F y ∂mu g ρ) := lintegral_const_mul _ hF
    _≤ENNReal.ofReal ((q N)^p)*ENNReal.ofReal (C*(q N)^(3-p)) := by gcongr;exact hb ρ hρ (q N) hq hq2 x
    _=_ := by
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _),mul_left_comm,←Real.rpow_add hq,add_sub_cancel]
      norm_num [Real.rpow_natCast]

end ThermalChaos.StopProofs
