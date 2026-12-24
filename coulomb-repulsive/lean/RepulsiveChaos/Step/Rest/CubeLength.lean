module
public import RepulsiveChaos.Step.Geometry
public import RepulsiveChaos.Likelihood.IdentityProof

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Finite coordinate box of grid cells around a point. A closed cube
touching a point within distance d of the anchor has indices differing
by at most two from the floor cell. -/
noncomputable def cubeNearBox (d : ℝ) (x : Pos) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun k : Fin 3 => Finset.Icc (⌊x k/d⌋-2) (⌊x k/d⌋+2))

theorem cubeNearBox_card (d : ℝ) (x : Pos) : (cubeNearBox d x).card=125 := by
  unfold cubeNearBox
  rw [Fintype.card_piFinset]
  have he (k : Fin 3) : (Finset.Icc (⌊x k/d⌋-2) (⌊x k/d⌋+2)).card=5 := by
    rw [Int.card_Icc]
    omega
  simp [he,Fin.prod_univ_three]

theorem mem_cubeNearBox (d : ℝ) (hd : 0 < d) (x y : Pos) (hxy : ‖y-x‖ < d)
    (c : Fin 3 → ℤ) (hy : y ∈ closedCube d c) : c ∈ cubeNearBox d x := by
  unfold cubeNearBox
  rw [Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have hfloor := floorCell_diff_le hd hxy k
  have he : c k ≤ floorCell d y k ∧ floorCell d y k ≤ c k+1 := by
    unfold floorCell
    have h := hy k
    constructor
    · exact Int.le_floor.mpr ((le_div_iff₀ hd).mpr (by nlinarith [h.1]))
    · apply Int.floor_le_iff.mpr
      exact (div_lt_iff₀ hd).mpr (by push_cast; nlinarith [h.2])
  rw [abs_le] at hfloor
  unfold floorCell at hfloor he
  omega

/-- A finite family of arclength bins covers all cubes touched by the
curve, with count linear in length. No time-grid velocity bound is used. -/
theorem curve_cube_cover (a b d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L)
    (X : ℝ → Pos) (ell : ℝ → ℝ)
    (hbound : ∀ t ∈ Icc a b,0 ≤ ell t ∧ ell t ≤ L)
    (hgap : ∀ t ∈ Icc a b,∀ v ∈ Icc a b, ‖X t-X v‖ ≤ |ell t-ell v|) :
    ∃ cells : Finset (Fin 3 → ℤ), (∀ c : Fin 3 → ℤ,(∃ t ∈ Icc a b,X t ∈ closedCube d c) → c ∈ cells) ∧
      (cells.card:ℝ) ≤ 125*(1+L/d) := by
  let B := Finset.Icc (0:ℤ) ⌊L/d⌋
  let anchor (n : ℤ) : Pos := if h : ∃ t ∈ Icc a b,⌊ell t/d⌋=n then X (Classical.choose h) else 0
  let cells := B.biUnion (fun n => cubeNearBox d (anchor n))
  refine ⟨cells,?_,?_⟩
  · intro c hc
    obtain ⟨t,ht,hc⟩ := hc
    let n := ⌊ell t/d⌋
    have hn : n ∈ B := by
      unfold B
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_nonneg.mpr (div_nonneg (hbound t ht).1 hd.le),
        Int.floor_mono (div_le_div_of_nonneg_right (hbound t ht).2 hd.le)⟩
    have h : ∃ v ∈ Icc a b,⌊ell v/d⌋=n := ⟨t,ht,rfl⟩
    let v := Classical.choose h
    have hv := (Classical.choose_spec h).1
    have hvn := (Classical.choose_spec h).2
    have hdist : |ell t-ell v| < d := by
      have ht₁ := Int.floor_le (ell t/d)
      have ht₂ := Int.lt_floor_add_one (ell t/d)
      have hv₁ := Int.floor_le (ell v/d)
      have hv₂ := Int.lt_floor_add_one (ell v/d)
      rw [hvn] at hv₁ hv₂
      change (n:ℝ) ≤ ell t/d at ht₁
      change ell t/d < (n:ℝ)+1 at ht₂
      have hf1 := (le_div_iff₀ hd).mp ht₁
      have hf2 := (div_lt_iff₀ hd).mp ht₂
      have hg1 := (le_div_iff₀ hd).mp hv₁
      have hg2 := (div_lt_iff₀ hd).mp hv₂
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    refine Finset.mem_biUnion.mpr ⟨n,hn,?_⟩
    unfold anchor
    rw [dif_pos h]
    exact mem_cubeNearBox d hd (X v) (X t) ((hgap t ht v hv).trans_lt hdist) c hc
  · have hcard : (cells.card:ℝ) ≤ ∑ n ∈ B,((cubeNearBox d (anchor n)).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hcount : (B.card:ℝ) ≤ 1+L/d := by
      unfold B
      rw [Int.card_Icc]
      have hfloor : 0 ≤ ⌊L/d⌋ := Int.floor_nonneg.mpr (by positivity)
      have he : 0 ≤ ⌊L/d⌋+1-0 := by omega
      have hcast : (((⌊L/d⌋+1-0).toNat:ℕ):ℝ) = (⌊L/d⌋:ℝ)+1 := by
        have hh := Int.toNat_of_nonneg he
        simp only [sub_zero] at hh ⊢
        exact_mod_cast hh
      rw [hcast]
      linarith [Int.floor_le (L/d)]
    calc
      _ ≤ ∑ n ∈ B,((cubeNearBox d (anchor n)).card:ℝ) := hcard
      _ = 125*(B.card:ℝ) := by simp [cubeNearBox_card,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by norm_num)

/-- Continuous-speed arclength parametrization for an actual good path. -/
theorem physical_label_cube_cover {N : ℕ} (δ σ a b d : ℝ) (hd : 0 < d) (hab : a ≤ b)
    (Z : Config N) (hZ : Z ∈ goodInitial δ σ) (i : Fin N) :
    ∃ cells : Finset (Fin 3 → ℤ),
      (∀ c : Fin 3 → ℤ, touchesCube (fun t => particleFlow δ σ t Z) a b d i c → c ∈ cells) ∧
      (cells.card:ℝ) ≤ 125*(1+(∫ t in a..b, ‖(particleFlow δ σ t Z i).2‖)/d) := by
  let X := fun t => (particleFlow δ σ t Z i).1
  let W := fun t => (particleFlow δ σ t Z i).2
  let ell := fun t => ∫ v in a..t,‖W v‖
  let L := ell b
  have hc : Continuous W := continuous_snd.comp (particleFlow_cont_all δ σ Z |> (continuous_apply i).comp)
  have hder (t : ℝ) : HasDerivAt X (W t) t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (flow_hasDerivAt hZ t i)
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  have hdiff (s t : ℝ) : ell t-ell s=∫ v in s..t,‖W v‖ := by
    unfold ell
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.norm.intervalIntegrable a s) (hc.norm.intervalIntegrable s t)]
    ring
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ ell t ∧ ell t ≤ L := by
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _,?_⟩
    have hh := intervalIntegral.integral_nonneg (μ:=volume) ht.2 (fun v _ => norm_nonneg (W v))
    rw [← hdiff] at hh
    linarith
  have hgap_ordered (t v : ℝ) (hvt : v ≤ t) : ‖X t-X v‖ ≤ |ell t-ell v| := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r) (hc.intervalIntegrable v t)
    rw [← he]
    have hh := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hvt (f:=W)
    rw [hdiff]
    exact hh.trans (le_abs_self _)
  have hgap (t : ℝ) (ht : t ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc a b) : ‖X t-X v‖ ≤ |ell t-ell v| := by
    rcases le_total v t with h|h
    · exact hgap_ordered t v h
    · rw [norm_sub_rev,abs_sub_comm]
      exact hgap_ordered v t h
  exact curve_cube_cover a b d L hd hL X ell hbound hgap

/-- Every cube in a whole-component union is touched by some retained
label; the path-length cover therefore bounds the size of that union. -/
theorem whole_component_cube_count {N : ℕ} (δ σ a b d : ℝ) (hd : 0 < d) (hab : a ≤ b)
    (Z : Config N) (hZ : Z ∈ goodInitial δ σ) (S : Finset (Fin N))
    (hS : WholeComponents (fun t => particleFlow δ σ t Z) a b d S) :
    ((⋃ i ∈ S,componentCubes (fun t => particleFlow δ σ t Z) a b d i).ncard:ℝ) ≤
      125*((S.card:ℝ)+(∫ t in a..b,∑ i ∈ S,‖(particleFlow δ σ t Z i).2‖)/d) := by
  let γ : ℝ → Config N := fun t => particleFlow δ σ t Z
  choose cells hcover hcard using fun i : Fin N => physical_label_cube_cover δ σ a b d hd hab Z hZ i
  let U := S.biUnion cells
  let B : Set (Fin 3 → ℤ) := ⋃ i ∈ S,componentCubes γ a b d i
  have hsub : B ⊆ (↑U : Set (Fin 3 → ℤ)) := by
    intro c hc
    obtain ⟨i,hic⟩ := Set.mem_iUnion.mp hc
    obtain ⟨hi,hc⟩ := Set.mem_iUnion.mp hic
    have hu := reach_used γ a b d i (Sum.inr c) hc c rfl
    obtain ⟨j,hj⟩ := hu
    have hji : sameComponent γ a b d i j := hc.tail (show stepEdge γ a b d (Sum.inr c) (Sum.inl j) from hj)
    exact Finset.mem_biUnion.mpr ⟨j,hS i hi j hji,hcover j c hj⟩
  have hc : (B.ncard:ℝ) ≤ U.card := by
    exact_mod_cast ((Set.ncard_le_ncard hsub U.finite_toSet).trans_eq (Set.ncard_coe_finset U))
  have hh : (U.card:ℝ) ≤ ∑ i ∈ S,((cells i).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
  have hI (i : Fin N) : IntervalIntegrable (fun t => ‖(γ t i).2‖) volume a b :=
    (continuous_snd.comp ((continuous_apply i).comp (particleFlow_cont_all δ σ Z))).norm.intervalIntegrable _ _
  calc
    _ ≤ ∑ i ∈ S,((cells i).card:ℝ) := hc.trans hh
    _ ≤ ∑ i ∈ S,125*(1+(∫ t in a..b,‖(γ t i).2‖)/d) := Finset.sum_le_sum fun i _ => hcard i
    _ = _ := by
      simp_rw [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div]
      rw [intervalIntegral.integral_finsetSum (fun i _ => hI i)]
      ring

end RepulsiveChaos.StepRest
