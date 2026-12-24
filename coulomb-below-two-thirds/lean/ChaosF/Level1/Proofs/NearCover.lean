module
public import ChaosF.Level1.Proofs.CoverTuple

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set CoulombCutoff
open scoped ENNReal

/-- Mutual terms of a separated tuple are zero before centring. Hence their
removal costs at most the sum of the mean norms, uniformly over receivers. -/
theorem near_remove_tuple {N n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (a : Phase→Phase→Pos) (Z : Fin N→Phase) (i : Fin n→Fin N)
    (ℓ L ρs ts mInf : ℝ) (hρs : 2*ℓ<ρs) (hℓ : 0≤ℓ)
    (hloc : ∀ z z',‖z.2‖≤L^2→a z z'≠0→‖z.1-z'.1‖≤ℓ)
    (hslow : ∀ k,‖(Z (i k)).2‖≤L^2)
    (hsep : ∀ k l : Fin n,k ≠ l → ρs < ‖(Z (i k)).1-(Z (i l)).1‖)
    (hmean : ∀ z,‖z.2‖≤L^2→‖∫ z',a z z' ∂μ‖≤mInf) (hmn : (n:ℝ)*mInf≤ts)
    (k : Fin n) :
    let J := Finset.univ.filter (fun j=>j∉Finset.univ.image i)
    ‖∑ j∈Finset.univ.erase (i k),(a (Z (i k)) (Z j)-∫ w,a (Z (i k)) w ∂μ)‖≤
      ‖∑ j∈J,(a (Z (i k)) (Z j)-∫ w,a (Z (i k)) w ∂μ)‖+ts := by
  classical
  let I : Finset (Fin N) := Finset.univ.image i
  let J : Finset (Fin N) := Finset.univ.filter (fun j=>j∉I)
  let M := I.erase (i k)
  let v (j : Fin N) := a (Z (i k)) (Z j)-∫ w,a (Z (i k)) w ∂μ
  have hkI : i k∈I := Finset.mem_image_of_mem i (Finset.mem_univ k)
  have hd : Disjoint J M := Finset.disjoint_left.mpr fun j hj hM=>
    (Finset.mem_filter.mp hj).2 (Finset.mem_of_mem_erase hM)
  have hu : J∪M=Finset.univ.erase (i k) := by
    ext j
    simp only [J,M,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    constructor
    · rintro (hj|⟨hjk,_⟩)
      · exact fun h=>hj (h ▸ hkI)
      · exact hjk
    · intro hj
      by_cases hI : j∈I
      · exact Or.inr ⟨hj,hI⟩
      · exact Or.inl hI
  have hm0 : 0≤mInf := (norm_nonneg _).trans (hmean (Z (i k)) (hslow k))
  have hv (j : Fin N) (hj : j∈M) : ‖v j‖≤mInf := by
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hj)
    have hkl : k≠l := by
      intro h
      apply (Finset.mem_erase.mp hj).1
      rw [←hl,h]
    have ha0 : a (Z (i k)) (Z j)=0 := by
      by_contra h
      have hh := hloc _ _ (hslow k) h
      have hs := hsep k l hkl
      rw [hl] at hs
      linarith
    simp [v,ha0,hmean (Z (i k)) (hslow k)]
  have hc : M.card≤n := (Finset.card_erase_le).trans ((Finset.card_image_le).trans_eq (by simp))
  have hsum : ‖∑ j∈M,v j‖≤ts := by
    calc _≤∑ j∈M,‖v j‖ := norm_sum_le _ _
      _≤∑ _j∈M,mInf := Finset.sum_le_sum fun j hj=>hv j hj
      _=(M.card:ℝ)*mInf := by simp
      _≤(n:ℝ)*mInf := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hm0
      _≤ts := hmn
  change ‖∑ j∈Finset.univ.erase (i k),v j‖≤‖∑ j∈J,v j‖+ts
  rw [←hu,Finset.sum_union hd]
  exact (norm_add_le _ _).trans (add_le_add_right hsum _)

theorem near_cover_probability_proof {N n : ℕ} (hn : 1 ≤ n) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (a : Phase → Phase → Pos) (ha : Measurable (Function.uncurry a))
    {L ℓ ts σ2 mInf thr ρs lam : ℝ} (hts : 0 < ts) (hclip : ∀ z z', ‖a z z'‖ ≤ 2 * ts)
    (hfast : ∀ z z', L ^ 2 < ‖z'.2‖ → a z z' = 0)
    (hloc : ∀ z z', ‖z.2‖ ≤ L ^ 2 → a z z' ≠ 0 → ‖z.1 - z'.1‖ ≤ ℓ) (hρs : 2 * ℓ < ρs) (hℓ : 0 ≤ ℓ)
    (hvar : ∀ z, ‖z.2‖ ≤ L ^ 2 → (N : ℝ) * ∫ z', ‖a z z'‖ ^ 2 ∂μ ≤ σ2) (hσ2 : 0 ≤ σ2)
    (hmean : ∀ z, ‖z.2‖ ≤ L ^ 2 → ‖∫ z', a z z' ∂μ‖ ≤ mInf) (hmn : n * mInf ≤ ts)
    (hlam : 0 < lam) (hthr : 3 * (Real.sqrt (2 * σ2 * lam) + 2 * ts * lam) + ts ≤ thr) :
    have Bad : (Fin N → Phase) → Finset (Fin N) := fun Z => Finset.univ.filter (fun i =>
      ‖(Z i).2‖ ≤ L ^ 2 ∧ thr < ‖∑ k ∈ Finset.univ.erase i, (a (Z i) (Z k) - ∫ z', a (Z i) z' ∂μ)‖)
    (Measure.pi fun _ : Fin N => μ)
      {Z | ¬ ∃ M ⊆ Bad Z, M.card < n ∧ ∀ k ∈ Bad Z, ∃ b ∈ M, ‖(Z k).1 - (Z b).1‖ ≤ ρs} ≤
        ENNReal.ofReal (6 * (6 * (N : ℝ)) ^ n * Real.exp (-(n * lam))) := by
  classical
  let Bad (Z : Fin N→Phase) := Finset.univ.filter fun i=>‖(Z i).2‖≤L^2 ∧
    thr < ‖∑ j∈Finset.univ.erase i,(a (Z i) (Z j)-∫ w,a (Z i) w ∂μ)‖
  let C : Set (Fin N→Phase) := {Z|¬∃ M⊆Bad Z,M.card < n∧∀ k∈Bad Z,∃ b∈M,‖(Z k).1-(Z b).1‖≤ρs}
  let J (i : Fin n→Fin N) := Finset.univ.filter (fun j=>j∉Finset.univ.image i)
  let G (i : Fin n→Fin N) : Set (Fin N→Phase) := {Z|
    (∀ k,‖(Z (i k)).2‖≤L^2)∧∀ k l : Fin n,k ≠ l → ρs < ‖(Z (i k)).1-(Z (i l)).1‖}
  let R := Real.sqrt (2*((n:ℝ)*σ2)*((n:ℝ)*lam))+2/3*(2*ts+ts)*((n:ℝ)*lam)
  let q := Real.sqrt (2*σ2*lam)+2*ts*lam
  let E (i : Fin n→Fin N) (d : Fin n→Fin 3×Bool) : Set (Fin N→Phase) :=
    {Z|Z∈G i∧R≤∑ j∈J i,cover_scalar μ (fun k=>a (Z (i k))) d (Z j)}
  have hR : R≤(n:ℝ)*q := cover_threshold_scale n σ2 lam (2*ts+ts) (2*ts) hσ2 hlam.le (by ring_nf;linarith)
  have hE (i : Fin n→Fin N) (d : Fin n→Fin 3×Bool) :
      (Measure.pi fun _ : Fin N=>μ) (E i d)≤ENNReal.ofReal (Real.exp (-(n*lam))) := by
    have hG : MeasurableSet (G i) := by
      have he : G i=(⋂ k : Fin n,{Z|‖(Z (i k)).2‖≤L^2})∩
          ⋂ k : Fin n,⋂ l : Fin n,{Z|k ≠ l → ρs < ‖(Z (i k)).1-(Z (i l)).1‖} := by
        ext Z;simp [G]
      rw [he]
      refine (MeasurableSet.iInter fun k=>measurableSet_le
        ((measurable_snd.comp (measurable_pi_apply (i k))).norm) measurable_const).inter ?_
      refine MeasurableSet.iInter fun k=>MeasurableSet.iInter fun l=>?_
      by_cases hkl : k=l
      · have : {Z : Fin N→Phase|k ≠ l → ρs < ‖(Z (i k)).1-(Z (i l)).1‖}=univ := by ext Z;simp [hkl]
        rw [this];exact MeasurableSet.univ
      · have : {Z : Fin N→Phase|k ≠ l → ρs < ‖(Z (i k)).1-(Z (i l)).1‖}=
          {Z|ρs < ‖(Z (i k)).1-(Z (i l)).1‖} := by ext Z;simp [hkl]
        rw [this]
        exact measurableSet_lt measurable_const
          (((measurable_fst.comp (measurable_pi_apply (i k))).sub
            (measurable_fst.comp (measurable_pi_apply (i l)))).norm)
    have hdep : ∀ Z Z' : Fin N→Phase,(∀ j,j∉J i→Z j=Z' j)→
        (fun k=>a (Z (i k)))=(fun k=>a (Z' (i k)))∧(Z∈G i↔Z'∈G i) := by
      intro Z Z' h
      have he (k : Fin n) : Z (i k)=Z' (i k) := h _ (by simp [J,Finset.mem_image_of_mem i (Finset.mem_univ k)])
      exact ⟨funext fun k=>by rw [he],by simp [G,he]⟩
    have hdis (Z : Fin N→Phase) (hZ : Z∈G i) (z : Phase) (k l : Fin n) (hkl : k≠l) :
        a (Z (i k)) z=0∨a (Z (i l)) z=0 := by
      by_contra! h
      have h1 := hloc _ _ (hZ.1 k) h.1
      have h2 := hloc _ _ (hZ.1 l) h.2
      have h3 : ‖(Z (i k)).1-(Z (i l)).1‖≤2*ℓ := by
        calc _=‖((Z (i k)).1-z.1)+(z.1-(Z (i l)).1)‖ := by congr 1;abel
          _≤‖(Z (i k)).1-z.1‖+‖z.1-(Z (i l)).1‖ := norm_add_le _ _
          _≤_ := by rw [norm_sub_rev z.1];linarith
      linarith [hZ.2 k l hkl]
    have hm (Z : Fin N→Phase) (hZ : Z∈G i) : ∑ k : Fin n,‖∫ w,a (Z (i k)) w ∂μ‖≤ts := by
      calc _≤∑ _k : Fin n,mInf := Finset.sum_le_sum fun k _=>hmean _ (hZ.1 k)
        _=(n:ℝ)*mInf := by simp
        _≤_ := hmn
    have hv (Z : Fin N→Phase) (hZ : Z∈G i) :
        (N:ℝ)*(∑ k : Fin n,∫ z,‖a (Z (i k)) z‖^2 ∂μ)≤(n:ℝ)*σ2 := by
      rw [Finset.mul_sum]
      calc _≤∑ _k : Fin n,σ2 := Finset.sum_le_sum fun k _=>hvar _ (hZ.1 k)
        _=_ := by simp
    exact cover_tuple_tail μ (J i) (fun Z k=>a (Z (i k))) d (G i) hG
      (fun k=>by
        change Measurable (Function.uncurry a ∘ (fun p : (Fin N→Phase)×Phase=>(p.1 (i k),p.2)))
        exact ha.comp (((measurable_pi_apply (i k)).comp measurable_fst).prodMk measurable_snd))
      hdep (2*ts) ts ((n:ℝ)*σ2) ((n:ℝ)*lam) (by positivity) (by positivity)
      (by positivity) (mul_pos (by exact_mod_cast hn) hlam)
      (fun Z _ k z=>hclip _ _) hdis hm hv
  have hsub : C⊆⋃ i,⋃ d,E i d := by
    intro Z hZ
    obtain ⟨i,hsep,hbad⟩ := cover_or_tuple (fun i=>(Z i).1) (Bad Z) n ρs (by linarith) hZ
    have hslow (k : Fin n) : ‖(Z (i k)).2‖≤L^2 := (Finset.mem_filter.mp (hbad k)).2.1
    let row (k : Fin n) := ∑ j∈J i,(a (Z (i k)) (Z j)-∫ w,a (Z (i k)) w ∂μ)
    have hhigh (k : Fin n) : 3*q<‖row k‖ := by
      have hh := near_remove_tuple μ a Z i ℓ L ρs ts mInf hρs hℓ hloc hslow hsep hmean hmn k
      have hbad' := (Finset.mem_filter.mp (hbad k)).2.2
      change ‖∑ j∈Finset.univ.erase (i k),(a (Z (i k)) (Z j)-∫ w,a (Z (i k)) w ∂μ)‖≤‖row k‖+ts at hh
      dsimp [q]
      linarith
    obtain ⟨d,hd⟩ := cover_choose_directions row q hhigh
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨d,⟨hslow,hsep⟩,?_⟩⟩
    have hsum := cover_scalar_row_sum μ (fun k=>a (Z (i k))) d (J i) Z
    change R≤∑ j∈J i,cover_scalar μ (fun k=>a (Z (i k))) d (Z j)
    rw [←hsum]
    exact hR.trans hd
  change (Measure.pi fun _ : Fin N=>μ) C≤_
  simpa only [Fintype.card_fin] using cover_count_union (Measure.pi fun _ : Fin N=>μ) lam E C hsub hE

end ChaosF.Proofs
