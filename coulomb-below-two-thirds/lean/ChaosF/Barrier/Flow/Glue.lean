module
public import ChaosF.Barrier.Flow.Windows
public import ChaosF.Barrier.Flow.Density

@[expose] public section
namespace ChaosF.BarrierProofs
open ChaosF CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

theorem bf_field_agree {N : ℕ} {K : Pos→Pos} {k : ℝ→ℝ} (hk : ∀ x,K x=k ‖x‖ • x)
    (η : ℝ) (Z : Config N) (h : ∀ i j : Fin N,i≠j→η≤‖(Z i).1-(Z j).1‖) :
    particleField (bf_regKernel k η) Z=particleField K Z := by
  funext i
  unfold particleField particleForce
  congr 1;congr 1
  refine Finset.sum_congr rfl fun j hj=>?_
  exact bf_regKernel_agree K k hk η _ (h i j (Finset.mem_erase.mp hj).1.symm)

theorem bf_safe_agreement {N : ℕ} (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r)
    (hk : ∀ x,K x=k ‖x‖ • x) (hK : General.FlowKernel K)
    (Φ : ℕ→ℝ→Config N→Config N) (hΦ : BFFamily k Φ)
    (m n n' : ℕ) (hn : n≤n') (Z : Config N) (hsafe : bf_safe Φ m n Z) :
    bf_safe Φ m n' Z ∧ ∀ t∈Icc (-(m:ℝ)) m,Φ n' t Z=Φ n t Z := by
  let η := bf_eta n
  let η' := bf_eta n'
  have hηη' : η'≤η := bf_eta_antitone hn
  let γ := fun t=>Φ n t Z
  let γ' := fun t=>Φ n' t Z
  obtain ⟨⟨L,hL⟩,_⟩ := bf_regKernel_lip_bound K k hk0 hk hK η' (bf_eta_pos n')
  have hwin : IsSolOn (fun _=>particleField (bf_regKernel k η')) γ (-(m:ℝ)) m := by
    intro t ht
    have hD (i j : Fin N) (hij : i≠j) : η≤‖(γ t i).1-(γ t j).1‖ := (hsafe t ht i j hij).le
    have he := bf_field_agree hk η (γ t) hD
    have he' := bf_field_agree hk η' (γ t) (fun i j hij=>hηη'.trans (hD i j hij))
    change HasDerivWithinAt γ (particleField (bf_regKernel k η') (γ t)) _ t
    rw [he']
    exact ((he ▸ (hΦ.sol n).deriv Z t).hasDerivWithinAt)
  have hwin' : IsSolOn (fun _=>particleField (bf_regKernel k η')) γ' (-(m:ℝ)) m :=
    fun t _=>((hΦ.sol n').deriv Z t).hasDerivWithinAt
  have he := RepulsiveChaos.sol_eq_closed_window (RepulsiveChaos.regular_particleField_lip hL)
    (Nat.cast_nonneg m) hwin' hwin
    (continuous_iff_continuousAt.mpr fun t=>((hΦ.sol n').deriv Z t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t=>((hΦ.sol n).deriv Z t).continuousAt)
    (((hΦ.sol n').zero Z).trans ((hΦ.sol n).zero Z).symm)
  refine ⟨?_,he⟩
  intro t ht i j hij
  change η'<‖(γ' t i).1-(γ' t j).1‖
  rw [he t ht]
  exact hηη'.trans_lt (hsafe t ht i j hij)

theorem bf_safe_overlap {N : ℕ} (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r)
    (hk : ∀ x,K x=k ‖x‖ • x) (hK : General.FlowKernel K)
    (Φ : ℕ→ℝ→Config N→Config N) (hΦ : BFFamily k Φ)
    (m n m' n' : ℕ) (Z : Config N) (h : bf_safe Φ m n Z) (h' : bf_safe Φ m' n' Z)
    (t : ℝ) (ht : t∈Icc (-(m:ℝ)) m) (ht' : t∈Icc (-(m':ℝ)) m') :
    Φ n t Z=Φ n' t Z :=
  ((bf_safe_agreement K k hk0 hk hK Φ hΦ m n (max n n') (le_max_left _ _) Z h).2 t ht).symm.trans
    ((bf_safe_agreement K k hk0 hk hK Φ hΦ m' n' (max n n') (le_max_right _ _) Z h').2 t ht')

theorem bf_entire_regular_eventually {N : ℕ} (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r)
    (hk : ∀ x,K x=k ‖x‖ • x) (hK : General.FlowKernel K)
    (Φ : ℕ→ℝ→Config N→Config N) (hΦ : BFFamily k Φ)
    {Z : Config N} {γ : ℝ→Config N} (hγ : General.IsEntire K Z γ) (m : ℕ) :
    ∃ n₀ : ℕ,∀ n≥n₀,bf_safe Φ m n Z ∧
      ∀ t∈Icc (-(m:ℝ)) m,Φ n t Z=γ t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t=>(hγ.2.2 t).continuousAt
  have he (i j : Fin N) : ∀ᶠ n in atTop,i≠j→∀ t∈Icc (-(m:ℝ)) m,
      bf_eta n<‖(γ t i).1-(γ t j).1‖ := by
    by_cases hij : i=j
    · exact Eventually.of_forall fun n hh=>(hh hij).elim
    · let r := fun t=>‖(γ t i).1-(γ t j).1‖
      have hr : Continuous r := by fun_prop
      obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
        (show (Icc (-(m:ℝ)) (m:ℝ)).Nonempty from ⟨0,by exact ⟨neg_nonpos.mpr (Nat.cast_nonneg m),Nat.cast_nonneg m⟩⟩) hr.continuousOn
      have hr0 : 0<r u := norm_pos_iff.mpr (sub_ne_zero.mpr (hγ.2.1 u i j hij))
      exact (bf_eta_tendsto_zero.eventually_lt_const hr0).mono fun n hn _ t ht=>hn.trans_le (hmin ht)
  have hall : ∀ᶠ n in atTop,∀ i j : Fin N,i≠j→∀ t∈Icc (-(m:ℝ)) m,
      bf_eta n<‖(γ t i).1-(γ t j).1‖ := eventually_all.mpr fun i=>eventually_all.mpr fun j=>he i j
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hall
  refine ⟨n₀,fun n hn=>?_⟩
  let η := bf_eta n
  let γ' := fun t=>Φ n t Z
  obtain ⟨⟨L,hL⟩,_⟩ := bf_regKernel_lip_bound K k hk0 hk hK η (bf_eta_pos n)
  have hwin : IsSolOn (fun _=>particleField (bf_regKernel k η)) γ (-(m:ℝ)) m := by
    intro t ht
    change HasDerivWithinAt γ (particleField (bf_regKernel k η) (γ t)) _ t
    rw [bf_field_agree hk η (γ t) (fun i j hij=>(hn₀ n hn i j hij t ht).le)]
    exact (hγ.2.2 t).hasDerivWithinAt
  have hwin' : IsSolOn (fun _=>particleField (bf_regKernel k η)) γ' (-(m:ℝ)) m :=
    fun t _=>((hΦ.sol n).deriv Z t).hasDerivWithinAt
  have hEq := RepulsiveChaos.sol_eq_closed_window (RepulsiveChaos.regular_particleField_lip hL)
    (Nat.cast_nonneg m) hwin' hwin
    (continuous_iff_continuousAt.mpr fun t=>((hΦ.sol n).deriv Z t).continuousAt)
    hc (((hΦ.sol n).zero Z).trans hγ.1.symm)
  refine ⟨fun t ht i j hij=>?_,hEq⟩
  change η<‖(γ' t i).1-(γ' t j).1‖
  rw [hEq t ht]
  exact hn₀ n hn i j hij t ht

theorem bf_entire_of_safe {N : ℕ} (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r)
    (hk : ∀ x,K x=k ‖x‖ • x) (hK : General.FlowKernel K)
    (Φ : ℕ→ℝ→Config N→Config N) (hΦ : BFFamily k Φ)
    (Z : Config N) (h : ∀ m : ℕ,∃ n : ℕ,bf_safe Φ m n Z) :
    ∃ γ,General.IsEntire K Z γ := by
  classical
  choose n hn using h
  let m := fun t : ℝ=>Nat.ceil |t|+1
  have hm (t : ℝ) : |t|<(m t:ℝ) := by dsimp [m];push_cast;linarith [Nat.le_ceil |t|]
  have ht (t : ℝ) : t∈Icc (-(m t:ℝ)) (m t:ℝ) := abs_le.mp (hm t).le
  let γ := fun t : ℝ=>Φ (n (m t)) t Z
  have hagree (r : ℕ) (t : ℝ) (htk : t∈Icc (-(r:ℝ)) r) :
      γ t=Φ (n r) t Z :=
    bf_safe_overlap K k hk0 hk hK Φ hΦ (m t) (n (m t)) r (n r) Z (hn (m t)) (hn r) t (ht t) htk
  have hzero : γ 0=Z := (hΦ.sol _).zero Z
  have hsep : ∀ t,DistinctPositions (γ t) := by
    intro t i j hij he
    have hh := hn (m t) t (ht t) i j hij
    change bf_eta (n (m t))<‖(γ t i).1-(γ t j).1‖ at hh
    rw [he,sub_self,norm_zero] at hh
    exact (not_lt_of_ge (bf_eta_pos _).le) hh
  refine ⟨γ,hzero,hsep,?_⟩
  intro t
  let r := m t
  let γr := fun s=>Φ (n r) s Z
  have hr : t∈Ioo (-(r:ℝ)) (r:ℝ) := abs_lt.mp (hm t)
  have hloc : γ=ᶠ[𝓝 t] γr := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
    exact hagree r u ⟨hu.1.le,hu.2.le⟩
  have hder := (hΦ.sol (n r)).deriv Z t
  have hfield := bf_field_agree hk (bf_eta (n r)) (γr t)
    (fun i j hij=>(hn r t ⟨hr.1.le,hr.2.le⟩ i j hij).le)
  change HasDerivAt γr (particleField (bf_regKernel k (bf_eta (n r))) (γr t)) t at hder
  rw [hfield,←hloc.self_of_nhds] at hder
  exact hder.congr_of_eventuallyEq hloc

theorem bf_good_characterize {N : ℕ} (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r)
    (hk : ∀ x,K x=k ‖x‖ • x) (hK : General.FlowKernel K) (hN : 1≤N)
    (Φ : ℕ→ℝ→Config N→Config N) (hΦ : BFFamily k Φ) :
    (∀ Z : Config N,Z∈General.goodInitial K↔∀ m : ℕ,∃ n : ℕ,bf_safe Φ m n Z) ∧
    MeasurableSet (General.goodInitial (N:=N) K)∧
    volume (General.goodInitial (N:=N) K)ᶜ=0∧
    (∀ Z : Config N,Z∈General.goodInitial K→∃! γ,General.IsEntire K Z γ) := by
  have he : ∀ Z : Config N,Z∈General.goodInitial K↔∀ m : ℕ,∃ n : ℕ,bf_safe Φ m n Z := by
    intro Z
    constructor
    · rintro ⟨γ,hγ⟩ m
      obtain ⟨n,hn⟩ := bf_entire_regular_eventually K k hk0 hk hK Φ hΦ hγ m
      exact ⟨n,(hn n le_rfl).1⟩
    · intro h
      exact bf_entire_of_safe K k hk0 hk hK Φ hΦ Z h
  refine ⟨he,?_,?_,?_⟩
  · have hs : General.goodInitial (N:=N) K=⋂ m : ℕ,⋃ n : ℕ,{Z|bf_safe Φ m n Z} := by
      ext Z;simp [he]
    rw [hs]
    exact MeasurableSet.iInter fun m=>MeasurableSet.iUnion fun n=>bf_safe_meas hΦ m n
  · have hae : ∀ᵐ Z : Config N ∂(volume : Measure (Config N)),∀ m : ℕ,∃ n₀ : ℕ,∀ n≥n₀,bf_safe Φ m n Z :=
      ae_all_iff.mpr (bf_safe_ae K k hk0 hk hK N hN Φ hΦ)
    have hgood : ∀ᵐ Z : Config N ∂(volume : Measure (Config N)),Z∈General.goodInitial K := by
      filter_upwards [hae] with Z hZ
      apply (he Z).mpr
      intro m
      obtain ⟨n,hn⟩ := hZ m
      exact ⟨n,hn n le_rfl⟩
    exact ae_iff.mp hgood
  · intro Z hZ
    obtain ⟨γ,hγ⟩ := hZ
    refine ⟨γ,hγ,fun γ' hγ'=>?_⟩
    funext t
    obtain ⟨m,hm⟩ := exists_nat_ge |t|
    have ht : t∈Icc (-(m:ℝ)) m := abs_le.mp hm
    obtain ⟨n,hn⟩ := bf_entire_regular_eventually K k hk0 hk hK Φ hΦ hγ m
    obtain ⟨n',hn'⟩ := bf_entire_regular_eventually K k hk0 hk hK Φ hΦ hγ' m
    exact ((hn' (max n n') (le_max_right _ _)).2 t ht).symm.trans
      ((hn (max n n') (le_max_left _ _)).2 t ht)

end ChaosF.BarrierProofs
