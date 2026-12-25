module
public import RepulsiveChaos.Fast.Count.RankDuration

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- P1.5: radius-weighted count bounds the cardinality of any near row. -/
theorem localCountM_facts {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    (∀ τ, 0 ≤ localCountM a H τ i) ∧ ContinuousOn (fun τ => localCountM a H τ i) (Icc 0 (H * s)) ∧
    ∀ (τ : ℝ) (S : Finset (Fin n)), (∀ j ∈ S, j ≠ i ∧ scaledR a H τ i j ≤ 1) →
      (S.card : ℝ) / 8 ≤ localCountM a H τ i := by
  classical
  have hm : MapsTo (fun τ : ℝ => τ/H) (Icc 0 (H*s)) (Icc 0 p.T) := by
    intro t ht
    exact ⟨div_nonneg ht.1 hH.le,((div_le_iff₀ hH).2 (by nlinarith [ht.2])).trans hs.2⟩
  refine ⟨fun τ => fast_localCount_nonneg a H τ i,?_,?_⟩
  · unfold localCountM
    apply continuousOn_finsetSum
    intro j _
    have h : ContinuousOn (fun τ => scaledR a H τ i j) (Icc 0 (H*s)) := by
      unfold scaledR relR relX
      exact (((ha.continuous_x i).sub (ha.continuous_x j)).comp (continuousOn_id.div_const H) hm).norm
    apply ContinuousOn.rpow_const (continuousOn_const.add h)
    intro t _
    left
    change 1+scaledR a H t i j ≠ 0
    have hn : 0 ≤ scaledR a H t i j := norm_nonneg _
    linarith
  · intro τ S hS
    have hsub : S ⊆ Finset.univ.filter (fun j => i ≠ j) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm (hS j hj).1⟩
    calc
      _ = ∑ j ∈ S, (1/8:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ j ∈ S,(1+scaledR a H τ i j)^(-3:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hr : 0 ≤ scaledR a H τ i j := norm_nonneg _
        have h1 : 0 < 1+scaledR a H τ i j := by linarith
        have h2 : 1+scaledR a H τ i j ≤ 2 := by linarith [(hS j hj).2]
        have hh := Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num : (-3:ℝ) ≤ 0)
        norm_num [Real.rpow_neg,Real.rpow_ofNat] at hh
        simpa [Real.rpow_neg h1.le,Real.rpow_ofNat] using hh
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by have hh : 0 ≤ scaledR a H τ i k := norm_nonneg _; positivity)

/-- A common interval of length r/2 shared by at least half the row's long excursions. -/
theorem fast_common_interval {n : ℕ} (S : Finset (Fin n)) (E : Fin n → ℝ × ℝ) (τ r : ℝ)
    (hr : 0 < r) (hE : ∀ j ∈ S, τ ∈ Ioo (E j).1 (E j).2 ∧ r ≤ (E j).2-(E j).1) :
    ∃ U : Finset (Fin n), U ⊆ S ∧ S.card ≤ 2*U.card ∧
      ∃ α β : ℝ, β-α = r/2 ∧ ∀ j ∈ U, Icc α β ⊆ Icc (E j).1 (E j).2 := by
  classical
  let F := S.filter (fun j => τ+r/2 ≤ (E j).2)
  let B := S.filter (fun j => ¬ τ+r/2 ≤ (E j).2)
  have hc : F.card+B.card=S.card := Finset.card_filter_add_card_filter_not _
  rcases le_total B.card F.card with h|h
  · refine ⟨F,Finset.filter_subset _ _,by omega,τ,τ+r/2,by ring,?_⟩
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Icc_subset_Icc (hE j hj'.1).1.1.le hj'.2
  · refine ⟨B,Finset.filter_subset _ _,by omega,τ-r/2,τ,by ring,?_⟩
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have h := hE j hj'.1
    exact Icc_subset_Icc (by linarith [h.2,lt_of_not_ge hj'.2]) h.1.2.le

/-- P1.6: absolute rank threshold from the common half-interval. -/
theorem fast_rank_threshold :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H * s), ∀ i : Fin n, ∀ r > 0, ∀ m : ℕ, 1 ≤ m →
        m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
        r ≤ C / Real.sqrt (ell p H * m) := by
  refine ⟨Real.sqrt 32,by positivity,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1 τ hτ i r hr m hm hmS
  classical
  let S := Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)
  have hEx (j : Fin n) (hj : j ∈ S) : ∃ e, ActiveAt p a H s rho c τ i j e ∧ r ≤ e.2-e.1 :=
    active_duration_exists p a H s rho c τ i j r hr (Finset.mem_filter.mp hj).2
  let E (j : Fin n) : ℝ × ℝ := if hj : j ∈ S then (hEx j hj).choose else (0,0)
  have hE (j : Fin n) (hj : j ∈ S) : ActiveAt p a H s rho c τ i j (E j) ∧ r ≤ (E j).2-(E j).1 := by
    simpa [E,hj] using (hEx j hj).choose_spec
  obtain ⟨U,hUS,hcard,α,β,hlen,hU⟩ := fast_common_interval S E τ r hr
    (fun j hj => ⟨(hE j hj).1.2.2.2,(hE j hj).2⟩)
  have hmS' : m ≤ S.card := hmS
  have hUpos : 0 < U.card := by omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hUpos
  obtain ⟨hact,hd⟩ := hE j (hUS hj)
  have he := hact.2.1
  have hfast := hact.2.2.1
  let e := E j
  have hab : α ≤ β := by linarith
  have hHp := StressChord.speedScale_pos hH
  have hell : 0 < ell p H := by unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; positivity
  have hsub := hU j hj
  have hI : Icc α β ⊆ Icc 0 (H*s) := hsub.trans (retained_time_mem he)
  have hpt (t : ℝ) (ht : t ∈ Icc α β) : (U.card:ℝ)/8 ≤ localCountM a H t i := by
    refine (localCountM_facts p a ha H s hHp hs i).2.2 t U ?_
    intro k hk
    have hactive := (hE k (hUS hk)).1
    exact ⟨hactive.1.symm,(retained_radius_le hactive.2.1 t (hU k hk ht)).trans hrho.2⟩
  let M (t : ℝ) := localCountM a H t i + localCountM a H t j
  have hMi : IntegrableOn (fun t => localCountM a H t i) (Icc α β) :=
    ((localCountM_facts p a ha H s hHp hs i).2.1.integrableOn_Icc).mono_set hI
  have hM : IntegrableOn M (Icc e.1 e.2) := (((localCountM_facts p a ha H s hHp hs i).2.1.add
    (localCountM_facts p a ha H s hHp hs j).2.1).integrableOn_Icc).mono_set (retained_time_mem he)
  have hMnon (t : ℝ) : 0 ≤ M t := add_nonneg (fast_localCount_nonneg a H t i) (fast_localCount_nonneg a H t j)
  have hMiM : ∀ t ∈ Icc α β, localCountM a H t i ≤ M t := by intro t _; dsimp [M]; linarith [fast_localCount_nonneg a H t j]
  have hlow : (r/2)*((U.card:ℝ)/8) ≤ ∫ t in Icc e.1 e.2,M t := by
    calc
      _ = ∫ t in Icc α β, ((U.card:ℝ)/8) := by rw [setIntegral_const,Real.volume_real_Icc_of_le hab,hlen,smul_eq_mul]
      _ ≤ ∫ t in Icc α β, localCountM a H t i :=
        setIntegral_mono_on continuous_const.continuousOn.integrableOn_Icc hMi measurableSet_Icc hpt
      _ ≤ ∫ t in Icc α β,M t := setIntegral_mono_on hMi (hM.mono_set hsub) measurableSet_Icc hMiM
      _ ≤ _ := setIntegral_mono_set hM (Filter.Eventually.of_forall hMnon) (Filter.Eventually.of_forall hsub)
  have hsize : (m:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast (hmS.trans hcard)
  have hlow' : r*(m:ℝ)/32 ≤ ∫ t in Icc e.1 e.2,M t := by
    refine le_trans ?_ hlow
    nlinarith [mul_le_mul_of_nonneg_left hsize hr.le]
  have hnonint : 0 ≤ ∫ t in Icc e.1 e.2,M t := setIntegral_nonneg measurableSet_Icc (fun t _ => hMnon t)
  have hbound : ell p H*(m:ℝ)*r^2 ≤ 32 := by
    have hI' : ell p H*r*(r*(m:ℝ)/32) ≤ c := calc
      _ ≤ ell p H*r*(∫ t in Icc e.1 e.2,M t) := mul_le_mul_of_nonneg_left hlow' (by positivity)
      _ ≤ ell p H*(e.2-e.1)*(∫ t in Icc e.1 e.2,M t) := by gcongr
      _ ≤ _ := hfast
    nlinarith
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hm)
  have hpos : 0 < Real.sqrt (ell p H*(m:ℝ)) := by positivity
  apply (le_div_iff₀ hpos).2
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
  nlinarith

end RepulsiveChaos
