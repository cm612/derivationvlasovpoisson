module
public import ThermalChaos.Stop.Time.InitialTail

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem initial_failure_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N {Z | ¬ InitGood g a ρ M Z} ≤
          ENNReal.ofReal (C * Real.exp (-c * M) + C / N) := by
  obtain ⟨ha,ha',hD,hR,hL⟩ := hrow
  obtain ⟨CD,hCD,ND,hDb⟩ := hD 0
  obtain ⟨CR,hCR,NR,hRb⟩ := hR
  obtain ⟨cL,CL,hcL,hCL,NL,hLb⟩ := hL
  obtain ⟨C₁,hC₁,hcover⟩ := if_cover g hg Cρ a hCρ
  obtain ⟨CP,hCP,hPb⟩ := if_close_pair g hg Cρ hCρ
  let c := min (cL/2) (β/2)
  let A := CL*Real.exp (cL*C₁/2)
  let B := 2*CD*Real.exp (β*C₁/2)
  let C := CP+CR+2*A+B
  have hc : 0<c := lt_min (by positivity) (by positivity)
  have hA : 0<A := by unfold A;positivity
  have hB : 0<B := by unfold B;positivity
  have hC : 0<C := by unfold C;positivity
  refine ⟨c,C,hc,hC,max ND (max NR NL),?_⟩
  intro ρ hρ N hN0 hN M hM
  let ν := Measure.pi (fun _ : Fin N=>mu g ρ)
  let P := {X : Fin N→Position g|∃ i j : Fin N,i≠j∧pairDist g X i j≤4*q N}
  let L := {X : Fin N→Position g|(M-C₁)/2 < |Lval g a ρ X|}
  let R := {X : Fin N→Position g|50<Rval g a X}
  let D := {X : Fin N→Position g|Rval g a X≤50∧(M-C₁)/2 < |Dval g a ρ X|}
  have hLm := (stop_Lval_cont g hg Cρ a hCρ ha ha' ρ hρ N).measurable
  have hRm := Rval_meas g hg a ha ha' N
  have hDm := Dval_meas_of g Cρ a ρ hρ N (hKernel_meas_even g hg a ha ha' N).1
  have hPm : MeasurableSet P := initial_close_meas g N
  have hLm' : MeasurableSet L := measurableSet_lt measurable_const (continuous_abs.measurable.comp hLm)
  have hRm' : MeasurableSet R := measurableSet_lt measurable_const hRm
  have hDm' : MeasurableSet D := (measurableSet_le hRm measurable_const).inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp hDm))
  have hND : ND≤N := (le_max_left _ _).trans hN0
  have hNR : NR≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hNL : NL≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
  let u := fun _ : Fin N=>wrap g 0
  obtain ⟨_,hmark,hmap⟩ := markedLaw_facts g hg Cρ hCρ β hβ ρ hρ N 0 u
  have hDplus := hDb ρ hρ N hND (Nat.zero_le N) u β (by rw [abs_of_pos hβ];linarith)
  have hDminus := hDb ρ hρ N hND (Nat.zero_le N) u (-β) (by rw [abs_neg,abs_of_pos hβ];linarith)
  rw [hmark] at hDplus hDminus
  have hbP : ν P≤ENNReal.ofReal (CP/N) := hPb ρ hρ N hN
  have hbL : ν L≤ENNReal.ofReal (A*Real.exp (-c*M)) := by
    have hh := initial_L_tail ν (Lval g a ρ) hLm cL CL C₁ M hcL hCL (hLb ρ hρ N hNL hN)
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    change A*Real.exp (-(cL/2)*M)≤_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) hA.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by linarith)
  have hbD : ν D≤ENNReal.ofReal (B*Real.exp (-c*M)) := by
    have hh := initial_restricted_chernoff ν (Dval g a ρ) (Rval g a) hDm hRm β ((M-C₁)/2) CD hβ hCD.le hDplus hDminus
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : -(β*((M-C₁)/2))=β*C₁/2+(-(β/2)*M) := by ring
    rw [he,Real.exp_add,←mul_assoc]
    change B*Real.exp (-(β/2)*M)≤_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) hB.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by linarith)
  have hbR : ν R≤ENNReal.ofReal (CR/N) := by
    refine (hRb ρ hρ N hNR hN).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
    rw [div_eq_mul_inv,←Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hCR.le
  have hX : Measurable (configPos : Config g N→Fin N→Position g) :=
    measurable_pi_iff.mpr fun i=>(measurable_pi_apply i).fst
  have hsub : {Z : Config g N|¬InitGood g a ρ M Z}⊆configPos ⁻¹' (P∪L∪R∪D) := by
    intro Z hZ
    have hh := hcover ρ hρ N hN M ha ha' hZ
    simp only [mem_union,mem_setOf_eq,mem_preimage,P,L,R,D] at hh ⊢
    rcases hh with (((hp|hsmall)|hr)|hl)|hd
    · exact Or.inl (Or.inl (Or.inl hp))
    · have hll : (M-C₁)/2 < |Lval g a ρ (configPos Z)| := by linarith
      exact Or.inl (Or.inl (Or.inr hll))
    · exact Or.inl (Or.inr hr)
    · exact Or.inl (Or.inl (Or.inr hl))
    · exact Or.inr hd
  have hmap' : initialLaw g β ρ N (configPos ⁻¹' (P∪L∪R∪D))=ν (P∪L∪R∪D) := by
    rw [←Measure.map_apply hX (((hPm.union hLm').union hRm').union hDm')]
    exact congrArg (fun μ : Measure (Fin N→Position g)=>μ (P∪L∪R∪D)) hmap
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  calc
    _ ≤ initialLaw g β ρ N (configPos ⁻¹' (P∪L∪R∪D)) := measure_mono hsub
    _=ν (P∪L∪R∪D) := hmap'
    _≤ν P+ν L+ν R+ν D := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _≤ENNReal.ofReal (CP/N)+ENNReal.ofReal (A*Real.exp (-c*M))+ENNReal.ofReal (CR/N)+ENNReal.ofReal (B*Real.exp (-c*M)) :=
      add_le_add (add_le_add (add_le_add hbP hbL) hbR) hbD
    _≤_ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold C
      have he := Real.exp_pos (-c*M)
      have hn := inv_pos.mpr hNpos
      simp only [div_eq_mul_inv]
      nlinarith [mul_nonneg hCP.le he.le,mul_nonneg hCR.le he.le,mul_nonneg hA.le he.le,
        mul_nonneg hA.le hn.le,mul_nonneg hB.le hn.le]

end ThermalChaos.StopProofs
