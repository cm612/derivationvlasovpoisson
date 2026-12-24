module
public import ThermalChaos.Stop.Time.Assembly
public import ThermalChaos.Paths.Force.Radial
public import ThermalChaos.Stop.Shared.MarkPairBound
public import ThermalChaos.Partition.Split

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem initial_J_zero (g : Geometry) (N : ℕ) (hN : 2≤N) (X : Fin N→Position g)
    (h : ∀ i j : Fin N,i≠j→4*q N<pairDist g X i j) : Jval g X=0 := by
  have hq : 0<q N := by unfold q;positivity
  have hj (i j : Fin N) (hij : i<j) : jKernel g N ((X i).val-(X j).val)=0 := by
    have hd : q N<distance g (X i).val (X j).val := (by linarith : q N<4*q N).trans (h i j hij.ne)
    have he : distance g ((X i).val-(X j).val) 0=distance g (X i).val (X j).val := by cases g <;> simp [distance]
    unfold jKernel
    rw [he,one_div,max_eq_right]
    exact sub_nonpos.mpr (inv_le_inv₀ (hq.trans hd) hq |>.mpr hd.le)
  unfold Jval
  have hs : (∑ i : Fin N,∑ j∈Finset.Ioi i,jKernel g N ((X i).val-(X j).val))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact Finset.sum_eq_zero fun j hjm=>hj i j (Finset.mem_Ioi.mp hjm)
  rw [hs,mul_zero]

theorem if_cover (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ρ : Position g → ℝ), probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ M : ℝ, 0 < a → a < 1/16 →
        {Z : Config g N | ¬ InitGood g a ρ M Z} ⊆
          {Z | ∃ i j : Fin N, i ≠ j ∧ pairDist g (configPos Z) i j ≤ 4 * q N} ∪
          {Z | M < |Lval g a ρ (configPos Z)|} ∪ {Z | 50 < Rval g a (configPos Z)} ∪
          {Z | (M - C₁) / 2 < |Lval g a ρ (configPos Z)|} ∪
          {Z | Rval g a (configPos Z) ≤ 50 ∧ (M - C₁) / 2 < |Dval g a ρ (configPos Z)|} := by
  obtain ⟨C,hC,hdec⟩ := split_decomposition g hg Cρ hCρ
  refine ⟨C,hC,?_⟩
  intro ρ hρ N hN M ha ha' Z hZ
  by_contra h
  simp only [mem_union,mem_setOf_eq,not_or,not_lt,not_exists,not_and,not_le] at h
  have hclose : ∀ i j : Fin N,i≠j→4*q N<pairDist g (configPos Z) i j := h.1.1.1.1
  have hL : |Lval g a ρ (configPos Z)|≤M := h.1.1.1.2
  have hR : Rval g a (configPos Z)≤50 := h.1.1.2
  have hL' : |Lval g a ρ (configPos Z)|≤(M-C)/2 := h.1.2
  have hD : |Dval g a ρ (configPos Z)|≤(M-C)/2 := h.2 hR
  have hq : 0<q N := by unfold q;positivity
  have hdist : PosDistinct g (configPos Z) := fun i j hij=>(by positivity : 0<4*q N).trans (hclose i j hij)
  have hdec' := (hdec a ha ha' ρ hρ N hN (configPos Z) hdist).1
  rw [initial_J_zero g N hN _ hclose,add_zero] at hdec'
  have hB : |B g ρ (configPos Z)|≤M := by
    have he : B g ρ (configPos Z) = (B g ρ (configPos Z)-(Lval g a ρ (configPos Z)+Dval g a ρ (configPos Z)))+
      (Lval g a ρ (configPos Z)+Dval g a ρ (configPos Z)) := by ring
    rw [he]
    calc
      _≤|B g ρ (configPos Z)-(Lval g a ρ (configPos Z)+Dval g a ρ (configPos Z))|+
          |Lval g a ρ (configPos Z)|+|Dval g a ρ (configPos Z)| := by
        linarith [abs_add_le (B g ρ (configPos Z)-(Lval g a ρ (configPos Z)+Dval g a ρ (configPos Z))) (Lval g a ρ (configPos Z)+Dval g a ρ (configPos Z)),abs_add_le (Lval g a ρ (configPos Z)) (Dval g a ρ (configPos Z))]
      _≤_ := by linarith
  exact hZ ⟨hB,hL,hR,hclose⟩

theorem initial_pairDist_meas (g : Geometry) (N : ℕ) (i j : Fin N) :
    Measurable (fun X : Fin N→Position g=>pairDist g X i j) := by
  have hcoord (k : Fin N) : Measurable (fun X : Fin N→Position g=>(X k).val) :=
    measurable_subtype_coe.comp (measurable_pi_apply k)
  have hm : Measurable (fun X : Fin N→Position g=>distance g ((X i).val-(X j).val) 0) :=
    (ballDistance_meas g).comp ((hcoord i).sub (hcoord j))
  have he : (fun X : Fin N→Position g=>distance g ((X i).val-(X j).val) 0)=(fun X=>pairDist g X i j) := by
    funext X;cases g <;> simp [distance,pairDist]
  rwa [he] at hm

theorem initial_close_meas (g : Geometry) (N : ℕ) :
    MeasurableSet {X : Fin N→Position g|∃ i j : Fin N,i≠j∧pairDist g X i j≤4*q N} := by
  have he : {X : Fin N→Position g|∃ i j : Fin N,i≠j∧pairDist g X i j≤4*q N}=
    ⋃ i : Fin N,⋃ j : Fin N,⋃ _h : i≠j,{X : Fin N→Position g|pairDist g X i j≤4*q N} := by ext X;simp
  rw [he]
  exact MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun _=>
    measurableSet_le (initial_pairDist_meas g N i j) measurable_const

theorem if_close_pair (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      (Measure.pi fun _ : Fin N => mu g ρ)
        {X | ∃ i j : Fin N, i ≠ j ∧ pairDist g X i j ≤ 4 * q N} ≤ ENNReal.ofReal (C / N) := by
  obtain ⟨C,hC,hball⟩ := PathsProofs.force_ball_mass g hg Cρ hCρ
  refine ⟨64*C,by positivity,?_⟩
  intro ρ hρ N hN
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hq : 0<q N := by unfold q;positivity
  let ν := Measure.pi (fun _ : Fin N=>mu g ρ)
  let W := fun x y : Position g=>if distance g x.val y.val≤4*q N then (1:ℝ≥0∞) else 0
  have hmW : Measurable (Function.uncurry W) := Measurable.ite
    (measurableSet_le (PathsProofs.force_distance_meas g) measurable_const) measurable_const measurable_const
  have hW (x : Position g) : (∫⁻ y,W x y ∂mu g ρ)≤ENNReal.ofReal (C*(4*q N)^3) := by
    have he (y : Position g) : W x y={z : Position g|distance g x.val z.val≤4*q N}.indicator (fun _=>1:Position g→ℝ≥0∞) y := by
      unfold W;rw [indicator_apply];rfl
    simp_rw [he]
    rw [lintegral_indicator_const (measurableSet_le (PathsProofs.rowDistance_meas g x) measurable_const),one_mul]
    exact hball ρ hρ _ (by positivity) x
  have hpair (i j : Fin N) (hij : i≠j) : ν {X |pairDist g X i j≤4*q N}≤ENNReal.ofReal (C*(4*q N)^3) := by
    have hh := mark_pair_two_free g Cρ ρ hρ (fun _ : Fin N→Position g=>1) W measurable_const hmW
      1 (ENNReal.ofReal (C*(4*q N)^3)) i j hij ∅ (fun _=>wrap g 0) (by simp) (by simp) ?_ hW
    · have he (X : Fin N→Position g) : W (X i) (X j)={X : Fin N→Position g|pairDist g X i j≤4*q N}.indicator (fun _=>1:(Fin N→Position g)→ℝ≥0∞) X := by
        unfold W;rw [indicator_apply];rfl
      simp only [one_mul,markLawOn,Finset.notMem_empty,if_false] at hh
      change (∫⁻ X,W (X i) (X j) ∂ν)≤_ at hh
      simp_rw [he] at hh
      rw [lintegral_indicator_const (measurableSet_le (initial_pairDist_meas g N i j) measurable_const),one_mul] at hh
      exact hh
    · intro x
      have hprob := markLawOn_probability g Cρ ρ hρ (insert j (insert i ∅)) x
      rw [lintegral_const,one_mul]
      exact le_of_eq hprob.measure_univ
  let S := fun i j : Fin N=>{X : Fin N→Position g|i≠j∧pairDist g X i j≤4*q N}
  have hS (i j : Fin N) : ν (S i j)≤ENNReal.ofReal (C*(4*q N)^3) := by
    by_cases hij : i=j
    · simp [S,hij]
    · have hsub : S i j ⊆ {X : Fin N→Position g|pairDist g X i j≤4*q N} := fun X hx=>hx.2
      exact (measure_mono hsub).trans (hpair i j hij)
  have he : {X : Fin N→Position g|∃ i j : Fin N,i≠j∧pairDist g X i j≤4*q N}=⋃ i,⋃ j,S i j := by ext X;simp [S]
  change ν _≤_
  rw [he]
  calc
    _≤∑ i : Fin N,ν (⋃ j,S i j) := by simpa only [tsum_fintype] using measure_iUnion_le (μ:=ν) (fun i=>⋃ j,S i j)
    _≤∑ i : Fin N,∑ j : Fin N,ν (S i j) := Finset.sum_le_sum fun i _=>by
      simpa only [tsum_fintype] using measure_iUnion_le (μ:=ν) (S i)
    _≤∑ _i : Fin N,∑ _j : Fin N,ENNReal.ofReal (C*(4*q N)^3) := Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hS i j
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hn : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
      unfold q
      field_simp
      ring

end ThermalChaos.StopProofs
