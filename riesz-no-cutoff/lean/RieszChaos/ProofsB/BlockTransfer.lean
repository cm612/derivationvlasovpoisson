module

public import RieszChaos.ProofsB.PairSum

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

lemma equiv_piCongrLeft_eval {ι ι' Ω : Type*} (e : ι ≃ ι')
    (h : ι → Ω) (i : ι') :
    Equiv.piCongrLeft (fun _ : ι' => Ω) e h i = h (e.symm i) := by
  rw [← e.apply_symm_apply i]
  rw [show e.symm (e (e.symm i)) = e.symm i from e.symm_apply_apply (e.symm i)]
  exact Equiv.piCongrLeft_apply_apply (fun _ : ι' => Ω) e h (e.symm i)

section BlockTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ}
variable {h : Ω → Ω → ℝ}

noncomputable def blockEquiv
    {N : ℕ} (A B : Finset (Fin N)) (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) :
    ((Fin A.card → Ω) × (Fin B.card → Ω)) ≃ᵐ (Fin N → Ω) :=
  let eA : Fin A.card ≃ ↥A :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eB : Fin B.card ≃ ↥B :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let fA : (Fin A.card → Ω) ≃ᵐ (↥A → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥A => Ω) eA
  let fB : (Fin B.card → Ω) ≃ᵐ (↥B → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥B => Ω) eB
  let g : (↥A → Ω) × (↥B → Ω) ≃ᵐ (↥(A ∪ B) → Ω) :=
    MeasurableEquiv.piFinsetUnion (fun _ : Fin N => Ω) hdisj
  let eAB : ↥(A ∪ B) ≃ Fin N :=
    Equiv.subtypeUnivEquiv (p := fun x : Fin N => x ∈ A ∪ B)
      (by intro x; rw [hunion]; exact Finset.mem_univ x)
  let k : (↥(A ∪ B) → Ω) ≃ᵐ (Fin N → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => Ω) eAB
  (MeasurableEquiv.prodCongr fA fB).trans (g.trans k)

lemma blockEquiv_measurePreserving
    {N : ℕ} (A B : Finset (Fin N)) (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) :
    MeasurePreserving (blockEquiv (Ω := Ω) A B hdisj hunion)
      ((Measure.pi fun _ : Fin A.card => μ).prod
        (Measure.pi fun _ : Fin B.card => μ))
      (Measure.pi fun _ : Fin N => μ) := by
  let eA : Fin A.card ≃ ↥A :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eB : Fin B.card ≃ ↥B :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let fA : (Fin A.card → Ω) ≃ᵐ (↥A → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥A => Ω) eA
  let fB : (Fin B.card → Ω) ≃ᵐ (↥B → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥B => Ω) eB
  let g : (↥A → Ω) × (↥B → Ω) ≃ᵐ (↥(A ∪ B) → Ω) :=
    MeasurableEquiv.piFinsetUnion (fun _ : Fin N => Ω) hdisj
  let eAB : ↥(A ∪ B) ≃ Fin N :=
    Equiv.subtypeUnivEquiv (p := fun x : Fin N => x ∈ A ∪ B)
      (by intro x; rw [hunion]; exact Finset.mem_univ x)
  let k : (↥(A ∪ B) → Ω) ≃ᵐ (Fin N → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => Ω) eAB
  have hfA : MeasurePreserving fA (Measure.pi fun _ : Fin A.card => μ)
      (Measure.pi fun _ : ↥A => μ) :=
    measurePreserving_piCongrLeft (μ := fun _ : ↥A => μ) eA
  have hfB : MeasurePreserving fB (Measure.pi fun _ : Fin B.card => μ)
      (Measure.pi fun _ : ↥B => μ) :=
    measurePreserving_piCongrLeft (μ := fun _ : ↥B => μ) eB
  have hfg : MeasurePreserving g
      ((Measure.pi fun _ : ↥A => μ).prod (Measure.pi fun _ : ↥B => μ))
      (Measure.pi fun _ : ↥(A ∪ B) => μ) :=
    measurePreserving_piFinsetUnion hdisj (fun _ : Fin N => μ)
  have hk : MeasurePreserving k (Measure.pi fun _ : ↥(A ∪ B) => μ)
      (Measure.pi fun _ : Fin N => μ) :=
    measurePreserving_piCongrLeft (μ := fun _ : Fin N => μ) eAB
  have h1 : MeasurePreserving (MeasurableEquiv.prodCongr fA fB)
      ((Measure.pi fun _ : Fin A.card => μ).prod
        (Measure.pi fun _ : Fin B.card => μ))
      ((Measure.pi fun _ : ↥A => μ).prod (Measure.pi fun _ : ↥B => μ)) := by
    refine ⟨(MeasurableEquiv.prodCongr fA fB).measurable, ?_⟩
    have hfun : (⇑(MeasurableEquiv.prodCongr fA fB) :
        (Fin A.card → Ω) × (Fin B.card → Ω) → (↥A → Ω) × (↥B → Ω))
        = Prod.map fA fB := by
      funext q
      rfl
    rw [hfun]
    exact (hfA.prod hfB).map_eq
  have hcomp := hk.comp (hfg.comp h1)
  have hfun : (⇑(blockEquiv (Ω := Ω) A B hdisj hunion) :
      (Fin A.card → Ω) × (Fin B.card → Ω) → (Fin N → Ω))
      = ⇑k ∘ ⇑g ∘ ⇑(MeasurableEquiv.prodCongr fA fB) := by
    funext q
    rfl
  rw [hfun]
  exact hcomp

lemma blockEquiv_apply_of_mem_left
    {N : ℕ} (A B : Finset (Fin N)) (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ)
    (x : Fin A.card → Ω) (y : Fin B.card → Ω)
    {i : Fin N} (hi : i ∈ A) :
    blockEquiv (Ω := Ω) A B hdisj hunion (x, y) i =
      x ((Fintype.equivFinOfCardEq (Fintype.card_coe A)) ⟨i, hi⟩) := by
  let eA : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eAsym : Fin A.card ≃ ↥A := eA.symm
  let eB : ↥B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eBsym : Fin B.card ≃ ↥B := eB.symm
  let fA : (Fin A.card → Ω) ≃ᵐ (↥A → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥A => Ω) eAsym
  let fB : (Fin B.card → Ω) ≃ᵐ (↥B → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥B => Ω) eBsym
  let g : (↥A → Ω) × (↥B → Ω) ≃ᵐ (↥(A ∪ B) → Ω) :=
    MeasurableEquiv.piFinsetUnion (fun _ : Fin N => Ω) hdisj
  let eAB : ↥(A ∪ B) ≃ Fin N :=
    Equiv.subtypeUnivEquiv (p := fun x : Fin N => x ∈ A ∪ B)
      (by intro x; rw [hunion]; exact Finset.mem_univ x)
  let k : (↥(A ∪ B) → Ω) ≃ᵐ (Fin N → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => Ω) eAB
  have hblock : blockEquiv (Ω := Ω) A B hdisj hunion (x, y) =
      k (g ((fA x), (fB y))) := rfl
  have hk_eval : k (g ((fA x), (fB y))) i =
      (g ((fA x), (fB y))) (eAB.symm i) := by
    change (Equiv.piCongrLeft (fun _ : Fin N => Ω) eAB)
      (g ((fA x), (fB y))) i = _
    exact equiv_piCongrLeft_eval eAB _ i
  have heAB_symm : eAB.symm i = ⟨i, Finset.mem_union_left B hi⟩ := by
    ext
    rfl
  have hg_left : (g ((fA x), (fB y))) (eAB.symm i) =
      (fA x) ⟨i, hi⟩ := by
    rw [heAB_symm]
    change (Equiv.piFinsetUnion (fun _ : Fin N => Ω) hdisj)
      ((fA x), (fB y)) ⟨i, Finset.mem_union_left B hi⟩ = _
    exact Equiv.piFinsetUnion_left (fun _ : Fin N => Ω) hdisj hi (Finset.mem_union_left B hi)
  have hfA_eval : (fA x) ⟨i, hi⟩ = x (eA ⟨i, hi⟩) := by
    change (Equiv.piCongrLeft (fun _ : ↥A => Ω) eAsym) x ⟨i, hi⟩ = _
    rw [equiv_piCongrLeft_eval]
    rfl
  rw [hblock, hk_eval, hg_left, hfA_eval]


lemma blockEquiv_apply_of_mem_right
    {N : ℕ} (A B : Finset (Fin N)) (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ)
    (x : Fin A.card → Ω) (y : Fin B.card → Ω)
    {j : Fin N} (hj : j ∈ B) :
    blockEquiv (Ω := Ω) A B hdisj hunion (x, y) j =
      y ((Fintype.equivFinOfCardEq (Fintype.card_coe B)) ⟨j, hj⟩) := by
  let eA : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eAsym : Fin A.card ≃ ↥A := eA.symm
  let eB : ↥B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eBsym : Fin B.card ≃ ↥B := eB.symm
  let fA : (Fin A.card → Ω) ≃ᵐ (↥A → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥A => Ω) eAsym
  let fB : (Fin B.card → Ω) ≃ᵐ (↥B → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥B => Ω) eBsym
  let g : (↥A → Ω) × (↥B → Ω) ≃ᵐ (↥(A ∪ B) → Ω) :=
    MeasurableEquiv.piFinsetUnion (fun _ : Fin N => Ω) hdisj
  let eAB : ↥(A ∪ B) ≃ Fin N :=
    Equiv.subtypeUnivEquiv (p := fun x : Fin N => x ∈ A ∪ B)
      (by intro x; rw [hunion]; exact Finset.mem_univ x)
  let k : (↥(A ∪ B) → Ω) ≃ᵐ (Fin N → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => Ω) eAB
  have hblock : blockEquiv (Ω := Ω) A B hdisj hunion (x, y) =
      k (g ((fA x), (fB y))) := rfl
  have hk_eval : k (g ((fA x), (fB y))) j =
      (g ((fA x), (fB y))) (eAB.symm j) := by
    change (Equiv.piCongrLeft (fun _ : Fin N => Ω) eAB)
      (g ((fA x), (fB y))) j = _
    exact equiv_piCongrLeft_eval eAB _ j
  have heAB_symm : eAB.symm j = ⟨j, Finset.mem_union_right A hj⟩ := by
    ext
    rfl
  have hg_right : (g ((fA x), (fB y))) (eAB.symm j) =
      (fB y) ⟨j, hj⟩ := by
    rw [heAB_symm]
    change (Equiv.piFinsetUnion (fun _ : Fin N => Ω) hdisj)
      ((fA x), (fB y)) ⟨j, Finset.mem_union_right A hj⟩ = _
    exact Equiv.piFinsetUnion_right (fun _ : Fin N => Ω) hdisj hj (Finset.mem_union_right A hj)
  have hfB_eval : (fB y) ⟨j, hj⟩ = y (eB ⟨j, hj⟩) := by
    change (Equiv.piCongrLeft (fun _ : ↥B => Ω) eBsym) y ⟨j, hj⟩ = _
    rw [equiv_piCongrLeft_eval]
    rfl
  rw [hblock, hk_eval, hg_right, hfB_eval]


lemma block_integral_le
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {h : Ω → Ω → ℝ}
    (h_meas : Measurable (Function.uncurry h))
    (h_cent_first : ∀ z', ∫ z, h z z' ∂μ = 0)
    (h_cent_second : ∀ z, ∫ z', h z z' ∂μ = 0)
    (h_slice_first : ∀ z', Integrable (fun z => |h z z'| ^ p) μ)
    (h_slice_second : ∀ z, Integrable (fun z' => |h z z'| ^ p) μ)
    (h_prod_int : Integrable (fun q : Ω × Ω => |h q.1 q.2| ^ p) (μ.prod μ))
    {N : ℕ} (A B : Finset (Fin N)) (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) :
    Integrable (fun Z : Fin N → Ω =>
        abs (∑ i ∈ A, ∑ j ∈ B, h (Z i) (Z j)) ^ p)
      (Measure.pi fun _ : Fin N => μ) ∧
    (∫ Z : Fin N → Ω,
        abs (∑ i ∈ A, ∑ j ∈ B, h (Z i) (Z j)) ^ p
        ∂(Measure.pi fun _ : Fin N => μ))
      ≤ 4 * (A.card : ℝ) * (B.card : ℝ) *
          (∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)) := by
  let n := A.card
  let m := B.card
  let νn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n => μ
  let νm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m => μ
  let νN : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N => μ
  let eTot := blockEquiv (Ω := Ω) A B hdisj hunion
  have hmp : MeasurePreserving eTot (νn.prod νm) νN :=
    blockEquiv_measurePreserving (Ω := Ω) (μ := μ) A B hdisj hunion
  let G : (Fin n → Ω) × (Fin m → Ω) → ℝ :=
    fun q => |∑ i : Fin n, ∑ j : Fin m, h (q.1 i) (q.2 j)| ^ p
  let F : (Fin N → Ω) → ℝ := fun Z =>
    abs (∑ i ∈ A, ∑ j ∈ B, h (Z i) (Z j)) ^ p
  obtain ⟨hG_int, hG_bound⟩ :=
    pair_block_prod (μ := μ) (p := p) (h := h) hp1 hp2
      h_meas h_cent_first h_cent_second h_slice_first h_slice_second h_prod_int n m
  have hF_meas : Measurable F := by
    have hsum : Measurable (fun Z : Fin N → Ω =>
        ∑ i ∈ A, ∑ j ∈ B, h (Z i) (Z j)) := by
      apply Finset.measurable_fun_sum
      intro i hi
      apply Finset.measurable_fun_sum
      intro j hj
      have hpair : Measurable (fun Z : Fin N → Ω => (Z i, Z j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact h_meas.comp hpair
    exact (continuous_abs.measurable.comp hsum).pow_const p
  have hcomp_eq : ∀ q : (Fin n → Ω) × (Fin m → Ω), F (eTot q) = G q := by
    intro q
    rcases q with ⟨x, y⟩
    let eA : ↥A ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    let eB : ↥B ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe B)
    have heA : ∀ i : ↥A, eTot (x, y) i.1 = x (eA i) := by
      intro i
      have h := blockEquiv_apply_of_mem_left (Ω := Ω) A B hdisj hunion x y i.2
      simpa [eA] using h
    have heB : ∀ j : ↥B, eTot (x, y) j.1 = y (eB j) := by
      intro j
      have h := blockEquiv_apply_of_mem_right (Ω := Ω) A B hdisj hunion x y j.2
      simpa [eB] using h
    have hsum_eq : (∑ i ∈ A, ∑ j ∈ B, h (eTot (x, y) i) (eTot (x, y) j)) =
        ∑ i : Fin n, ∑ j : Fin m, h (x i) (y j) := by
      have hinner : ∀ i : Fin N, i ∈ A →
          (∑ j ∈ B, h (eTot (x, y) i) (eTot (x, y) j)) =
            ∑ j : Fin m, h (eTot (x, y) i) (y j) := by
        intro i hi
        calc (∑ j ∈ B, h (eTot (x, y) i) (eTot (x, y) j))
            = ∑ j : ↥B, h (eTot (x, y) i) (eTot (x, y) j.1) :=
              (Finset.sum_coe_sort B (fun j => h (eTot (x, y) i) (eTot (x, y) j))).symm
          _ = ∑ j : ↥B, h (eTot (x, y) i) (y (eB j)) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [heB j]
          _ = ∑ j : Fin m, h (eTot (x, y) i) (y j) :=
              Equiv.sum_comp eB (fun j : Fin m => h (eTot (x, y) i) (y j))
      calc (∑ i ∈ A, ∑ j ∈ B, h (eTot (x, y) i) (eTot (x, y) j))
          = ∑ i : ↥A, ∑ j ∈ B, h (eTot (x, y) i.1) (eTot (x, y) j) :=
            (Finset.sum_coe_sort A (fun i => ∑ j ∈ B, h (eTot (x, y) i) (eTot (x, y) j))).symm
        _ = ∑ i : ↥A, ∑ j : Fin m, h (eTot (x, y) i.1) (y j) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hinner i.1 i.2
        _ = ∑ i : ↥A, ∑ j : Fin m, h (x (eA i)) (y j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [heA i]
        _ = ∑ i : Fin n, ∑ j : Fin m, h (x i) (y j) :=
            Equiv.sum_comp eA (fun i : Fin n => ∑ j : Fin m, h (x i) (y j))
    simp only [F, G, eTot]
    rw [hsum_eq]
  have hF_int : Integrable F νN := by
    have hcomp_int : Integrable (F ∘ eTot) (νn.prod νm) := by
      have hfun : F ∘ eTot = G := funext hcomp_eq
      rw [hfun]
      exact hG_int
    have := (hmp.integrable_comp hF_meas.aestronglyMeasurable).mp
    exact this hcomp_int
  constructor
  · exact hF_int
  · have hchange : (∫ Z : Fin N → Ω, F Z ∂νN)
        = ∫ q : (Fin n → Ω) × (Fin m → Ω), F (eTot q) ∂(νn.prod νm) :=
      (hmp.integral_comp' (f := eTot) F).symm
    rw [hchange]
    have hfun : F ∘ eTot = G := funext hcomp_eq
    rw [show (∫ q : (Fin n → Ω) × (Fin m → Ω), F (eTot q) ∂(νn.prod νm))
          = ∫ q : (Fin n → Ω) × (Fin m → Ω), G q ∂(νn.prod νm) from by
        apply integral_congr_ae
        filter_upwards with q
        exact hcomp_eq q]
    have hG_bound' : (∫ q : (Fin n → Ω) × (Fin m → Ω), G q ∂(νn.prod νm))
        ≤ 4 * (n : ℝ) * (m : ℝ) *
            (∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)) := by
      simpa [G, n, m, νn, νm] using hG_bound
    simpa [n, m] using hG_bound'

end BlockTransfer

end RieszChaos.ProofsB
