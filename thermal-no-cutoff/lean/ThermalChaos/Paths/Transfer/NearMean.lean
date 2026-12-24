module
public import ThermalChaos.Paths.Transfer.NearWeighted

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem closePower_marked_mean (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0<β)
    (hCρ : 0<Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ ρ,probabilityDensity g Cρ ρ→∀ N : ℕ,N₀≤N→2≤N→
      ∀ i j : Fin N,i≠j→
      ∫⁻ X,ENNReal.ofReal (Pfun g s β a ρ X)*ENNReal.ofReal (closePower g N (X i) (X j))
        ∂(Measure.pi fun _ : Fin N=>mu g ρ)≤ENNReal.ofReal (C*q N) := by
  obtain ⟨D,hD,ND,hd⟩ := hrow.2.2.1 2
  obtain ⟨B,hB,hb⟩ := closePower_row g hg Cρ hCρ
  refine ⟨D*B,by positivity,ND,?_⟩
  intro ρ hρ N hN0 hN i j hij
  obtain ⟨hK,hEven⟩ := StopProofs.hKernel_meas_even g hg a hrow.1 hrow.2.1 N
  let P := fun X : Fin N→Position g=>ENNReal.ofReal (Pfun g s β a ρ X)
  let W := fun x y : Position g=>ENNReal.ofReal (closePower g N x y)
  have hmP : Measurable P := (StopProofs.Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal
  have hmW : Measurable (Function.uncurry W) := (closePower_meas g N).ennreal_ofReal
  have hcard : (insert j (insert i (∅ : Finset (Fin N)))).card=2 := by simp [hij.symm]
  have hmark (u : Fin N→Position g) : ∫⁻ X,P X ∂StopProofs.markLawOn g ρ (insert j (insert i ∅)) u≤ENNReal.ofReal D :=
    StopProofs.marked_P_row g s β a Cρ hβ ρ hρ N _ u hK hEven D
      (fun u'=>hd ρ hρ N hN0 hN u' (s.val*β) (StopProofs.sign_beta_bound s β hβ)) hcard
  have hh := StopProofs.mark_pair_two_free g Cρ ρ hρ P W hmP hmW _ _ i j hij ∅ (fun _=>wrap g 0)
    (by simp) (by simp) hmark (hb ρ hρ N hN)
  simp only [StopProofs.markLawOn,Finset.notMem_empty,if_false] at hh
  rw [←ENNReal.ofReal_mul hD.le,←mul_assoc] at hh
  exact hh

theorem weighted_near_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β a : ℝ)
    (ρ : Position g→ℝ) :
    ∀ K : ℝ,0<K → (∀ N : ℕ,2≤N→∀ X : Fin N→Position g,PosDistinct g X→
      ¬TwoClosePairs g X→∀ i j : Fin N,i≠j→
        (Sfun g X)^(1/2:ℝ)*nearForce g 0 (q N) (X i) (X j)≤K*closePower g N (X i) (X j)) →
      ∀ N : ℕ,2≤N→∀ X : Fin N→Position g,PosDistinct g X→
      Set.indicator {X | ¬TwoClosePairs g X}
        (fun X=>ENNReal.ofReal (Pfun g s β a ρ X*(Sfun g X)^(1/2:ℝ))*
          ENNReal.ofReal |Yforce g ρ 0 X-Yforce g ρ (q N) X|) X ≤
      ENNReal.ofReal (K*(q N)^2)*∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),
        ENNReal.ofReal (Pfun g s β a ρ X)*ENNReal.ofReal (closePower g N (X i) (X j)) := by
  intro K hK hk N hN X hdist
  have hq : 0<q N := by unfold q;positivity
  let P := Pfun g s β a ρ X
  let S := (Sfun g X)^(1/2:ℝ)
  have hP : 0≤P := transfer_P_nonneg g s β a ρ X
  have hS : 0≤S := Real.rpow_nonneg (zero_le_one.trans (transfer_S_ge_one g X)) _
  by_cases hT : ¬TwoClosePairs g X
  · rw [indicator_of_mem hT]
    rw [←ENNReal.ofReal_mul (mul_nonneg hP hS)]
    have hh : P*S*|Yforce g ρ 0 X-Yforce g ρ (q N) X|≤
      (K*(q N)^2)*∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),P*closePower g N (X i) (X j) := by
      calc
        _≤P*S*((q N)^2*∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),nearForce g 0 (q N) (X i) (X j)) :=
          mul_le_mul_of_nonneg_left (nearForce_difference g ρ N hN X) (mul_nonneg hP hS)
        _=(q N)^2*∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),P*(S*nearForce g 0 (q N) (X i) (X j)) := by
          simp_rw [←Finset.mul_sum];ring
        _≤(q N)^2*∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),P*(K*closePower g N (X i) (X j)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (hk N hN X hdist hT i j (Finset.mem_filter.mp hj).2.symm) hP
        _=_ := by simp_rw [←Finset.mul_sum];ring
    apply (ENNReal.ofReal_le_ofReal hh).trans_eq
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [ENNReal.ofReal_mul hP]
      · exact fun j _=>mul_nonneg hP (closePower_nonneg _ _ _ _)
    · exact fun i _=>Finset.sum_nonneg fun j _=>mul_nonneg hP (closePower_nonneg _ _ _ _)
  · rw [indicator_of_notMem hT];exact zero_le

theorem weighted_pair_meas {α : Type*} [MeasurableSpace α] (N : ℕ)
    (P : (Fin N→α)→ℝ≥0∞) (W : α→α→ℝ≥0∞) (hP : Measurable P)
    (hW : Measurable (Function.uncurry W)) (i j : Fin N) :
    Measurable (fun X : Fin N→α=>P X*W (X i) (X j)) := by
  have hp : Measurable (fun X : Fin N→α=>(X i,X j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hh : Measurable (fun X : Fin N→α=>W (X i) (X j)) := hW.comp hp
  exact hP.mul hh

set_option maxHeartbeats 600000 in
theorem weighted_near_mean (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0<β)
    (hCρ : 0<Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ ρ,probabilityDensity g Cρ ρ→∀ N : ℕ,N₀≤N→2≤N→
      ∫⁻ X,Set.indicator {X | ¬TwoClosePairs g X}
        (fun X=>ENNReal.ofReal (Pfun g s β a ρ X*(Sfun g X)^(1/2:ℝ))*
          ENNReal.ofReal |Yforce g ρ 0 X-Yforce g ρ (q N) X|) X
        ∂(Measure.pi fun _ : Fin N=>mu g ρ)≤ENNReal.ofReal (C*q N) := by
  obtain ⟨C,hC,NC,hc⟩ := closePower_marked_mean g hg s β Cρ a hβ hCρ hrow
  obtain ⟨K,hK,hk⟩ := weighted_near_pair g hg
  refine ⟨K*C,by positivity,NC,?_⟩
  intro ρ hρ N hN0 hN
  let ν := Measure.pi (fun _ : Fin N=>mu g ρ)
  let P := fun X : Fin N→Position g=>ENNReal.ofReal (Pfun g s β a ρ X)
  let W := fun x y : Position g=>ENNReal.ofReal (closePower g N x y)
  have hmP : Measurable P := (StopProofs.Pfun_meas_of g s β Cρ a ρ hρ N (StopProofs.hKernel_meas_even g hg a hrow.1 hrow.2.1 N).1).ennreal_ofReal
  have hmW : Measurable (Function.uncurry W) := (closePower_meas g N).ennreal_ofReal
  have hm := weighted_pair_meas N P W hmP hmW
  have hdistinct : ∀ᵐ X ∂ν,PosDistinct g X := by
    have hh := PartitionProofs.fm_ae_posDistinct g hg Cρ ρ hρ (N:=N) 0 (fun _=>wrap g 0) (by simp [MarksDistinct])
    simpa [markedLaw,ν] using hh
  have hq : 0<q N := by unfold q;positivity
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  calc
    _≤∫⁻ X,ENNReal.ofReal (K*(q N)^2)*∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),P X*W (X i) (X j) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hdistinct] with X hX
      exact weighted_near_pointwise g hg s β a ρ K hK hk N hN X hX
    _≤_ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>hm i j),
        lintegral_finsetSum' _ (fun i _=>(Finset.measurable_sum _ fun j _=>hm i j).aemeasurable)]
      have hs (i : Fin N) : (∫⁻ X,∑ j∈Finset.univ.filter (fun j=>j≠i),P X*W (X i) (X j) ∂ν)≤
          ∑ _j : Fin N,ENNReal.ofReal (C*q N) := by
        rw [lintegral_finsetSum' _ (fun j _=>(hm i j).aemeasurable)]
        exact (Finset.sum_le_sum fun j hj=>hc ρ hρ N hN0 hN i j (Finset.mem_filter.mp hj).2.symm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>zero_le))
      calc
        _≤ENNReal.ofReal (K*(q N)^2)*∑ _i : Fin N,∑ _j : Fin N,ENNReal.ofReal (C*q N) := by gcongr;exact hs _
        _=_ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (by positivity)]
          congr 1
          have he : (q N)^2*(N:ℝ)^2=1 := by rw [←mul_pow,hNq];norm_num
          calc _ = (K*C*q N)*((q N)^2*(N:ℝ)^2) := by ring
               _ = _ := by rw [he,mul_one]

theorem fet_near_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (hvel : PositionTransfer g s β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (fun Z => ENNReal.ofReal
          |Yforce g ρ 0 (configPos Z) - Yforce g ρ (q N) (configPos Z)|) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * q N) := by
  obtain ⟨C,hC,NC,hv⟩ := hvel
  obtain ⟨D,hD,ND,hd⟩ := weighted_near_mean g hg s β Cρ a hβ hCρ hrow
  refine ⟨C*D,by positivity,max NC ND,?_⟩
  intro ρ hρ N hN0 hN M A hM hA t ht
  have hm : Measurable (fun X : Fin N→Position g=>ENNReal.ofReal |Yforce g ρ 0 X-Yforce g ρ (q N) X|) :=
    (continuous_abs.measurable.comp ((Yforce_meas_all g hg Cρ hCρ ρ hρ.density N 0).sub
      (Yforce_meas_all g hg Cρ hCρ ρ hρ.density N (q N)))).ennreal_ofReal
  refine (hv ρ hρ N ((le_max_left _ _).trans hN0) hN M A hM hA t ht _ hm).trans ?_
  have hh := hd ρ hρ.density N ((le_max_right _ _).trans hN0) hN
  calc
    _≤ENNReal.ofReal (C*Real.exp (β*(M+Kfun M A t)))*ENNReal.ofReal (D*q N) := by gcongr
    _=_ := by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;ring

end ThermalChaos.PathsProofs
