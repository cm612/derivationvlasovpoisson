module
public import ChaosF.Level1.Proofs.CoverTuple

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set CoulombCutoff
open scoped ENNReal

theorem far_cover_probability_proof {N n : ℕ} (hn : 1 ≤ n) {Γ : Type*} [Fintype Γ] (pos : Γ → Pos)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (a : Γ → Phase → Pos) (ha : ∀ γ, Measurable (a γ))
    {ℓ b₀ σ2 thr ρs lam : ℝ} (hb₀ : 0 < b₀) (hbd : ∀ γ z', ‖a γ z'‖ ≤ b₀)
    (hloc : ∀ γ z', a γ z' ≠ 0 → ‖z'.1 - pos γ‖ ≤ ℓ) (hρs : 2 * ℓ < ρs) (hℓ : 0 ≤ ℓ)
    (hvar : ∀ γ, (N : ℝ) * ∫ z', ‖a γ z'‖ ^ 2 ∂μ ≤ σ2) (hσ2 : 0 ≤ σ2)
    {mInf : ℝ} (hmean : ∀ γ, ‖∫ z', a γ z' ∂μ‖ ≤ mInf) (hmn : n * mInf ≤ b₀)
    (hlam : 0 < lam) (hthr : 3 * (Real.sqrt (2 * σ2 * lam) + 2 * b₀ * lam) ≤ thr) :
    have Bad : (Fin N → Phase) → Finset Γ := fun Z => Finset.univ.filter (fun γ =>
      thr < ‖∑ k : Fin N, (a γ (Z k) - ∫ z', a γ z' ∂μ)‖)
    (Measure.pi fun _ : Fin N => μ)
      {Z | ¬ ∃ M ⊆ Bad Z, M.card < n ∧ ∀ γ ∈ Bad Z, ∃ γ' ∈ M, ‖pos γ - pos γ'‖ ≤ ρs} ≤
        ENNReal.ofReal (6 * (6 * (Fintype.card Γ : ℝ)) ^ n * Real.exp (-(n * lam))) := by
  classical
  let Bad (Z : Fin N→Phase) := Finset.univ.filter (fun γ=>thr < ‖∑ k : Fin N,(a γ (Z k)-∫ w,a γ w ∂μ)‖)
  let C : Set (Fin N→Phase) := {Z|¬∃ M⊆Bad Z,M.card < n∧∀ γ∈Bad Z,∃ γ'∈M,‖pos γ-pos γ'‖≤ρs}
  let G (i : Fin n→Γ) : Set (Fin N→Phase) := {Z | ∀ k l : Fin n,k ≠ l → ρs < ‖pos (i k)-pos (i l)‖}
  let R := Real.sqrt (2*((n:ℝ)*σ2)*((n:ℝ)*lam))+2/3*(b₀+b₀)*((n:ℝ)*lam)
  let q := Real.sqrt (2*σ2*lam)+2*b₀*lam
  let E (i : Fin n→Γ) (d : Fin n→Fin 3×Bool) : Set (Fin N→Phase) :=
    {Z|Z∈G i∧R≤∑ j : Fin N,cover_scalar μ (fun k=>a (i k)) d (Z j)}
  have hR : R≤(n:ℝ)*q := cover_threshold_scale n σ2 lam (b₀+b₀) (2*b₀) hσ2 hlam.le (by linarith)
  have hE (i : Fin n→Γ) (d : Fin n→Fin 3×Bool) :
      (Measure.pi fun _ : Fin N=>μ) (E i d)≤ENNReal.ofReal (Real.exp (-(n*lam))) := by
    have hG : MeasurableSet (G i) := by
      by_cases h : ∀ k l : Fin n,k ≠ l → ρs < ‖pos (i k)-pos (i l)‖
      · have : G i=univ := by ext Z; exact iff_of_true h (mem_univ Z)
        rw [this];exact MeasurableSet.univ
      · have : G i=∅ := by ext Z; exact iff_of_false h (notMem_empty Z)
        rw [this];exact MeasurableSet.empty
    have hdep : ∀ Z Z' : Fin N→Phase,(∀ j,j∉(Finset.univ : Finset (Fin N))→Z j=Z' j)→
        (fun k=>a (i k))=(fun k=>a (i k)) ∧ (Z∈G i↔Z'∈G i) := by
      intro Z Z' _;exact ⟨rfl,Iff.rfl⟩
    have hdis (Z : Fin N→Phase) (hZ : Z∈G i) (z : Phase) (k l : Fin n) (hkl : k≠l) :
        a (i k) z=0∨a (i l) z=0 := by
      by_contra! h
      have hh := hZ k l hkl
      have h1 := hloc (i k) z h.1
      have h2 := hloc (i l) z h.2
      have h3 : ‖pos (i k)-pos (i l)‖≤2*ℓ := by
        calc _=‖(pos (i k)-z.1)+(z.1-pos (i l))‖ := by congr 1;abel
          _≤‖pos (i k)-z.1‖+‖z.1-pos (i l)‖ := norm_add_le _ _
          _≤_ := by rw [norm_sub_rev (pos (i k))];linarith
      linarith
    have hm : ∑ k : Fin n,‖∫ w,a (i k) w ∂μ‖≤b₀ := by
      calc _≤∑ _k : Fin n,mInf := Finset.sum_le_sum fun k _=>hmean (i k)
        _=(n:ℝ)*mInf := by simp
        _≤_ := hmn
    have hv : (N:ℝ)*(∑ k : Fin n,∫ z,‖a (i k) z‖^2 ∂μ)≤(n:ℝ)*σ2 := by
      rw [Finset.mul_sum]
      calc _≤∑ _k : Fin n,σ2 := Finset.sum_le_sum fun k _=>hvar (i k)
        _=_ := by simp
    exact cover_tuple_tail μ Finset.univ (fun _ k=>a (i k)) d (G i) hG
      (fun k=>(ha (i k)).comp measurable_snd) hdep b₀ b₀ ((n:ℝ)*σ2) ((n:ℝ)*lam)
      hb₀.le (by positivity) (by positivity) (mul_pos (by exact_mod_cast hn) hlam)
      (fun _ _ k z=>hbd (i k) z) hdis (fun _ _=>hm) (fun _ _=>hv)
  have hsub : C⊆⋃ i,⋃ d,E i d := by
    intro Z hZ
    obtain ⟨i,hi,hbad⟩ := cover_or_tuple pos (Bad Z) n ρs (by linarith) hZ
    let row (k : Fin n) := ∑ j : Fin N,(a (i k) (Z j)-∫ w,a (i k) w ∂μ)
    have hhigh (k : Fin n) : 3*q<‖row k‖ :=
      hthr.trans_lt (Finset.mem_filter.mp (hbad k)).2
    obtain ⟨d,hd⟩ := cover_choose_directions row q hhigh
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨d,hi,?_⟩⟩
    have hsum := cover_scalar_row_sum μ (fun k=>a (i k)) d Finset.univ Z
    change R≤∑ j : Fin N,cover_scalar μ (fun k=>a (i k)) d (Z j)
    rw [←hsum]
    exact hR.trans hd
  exact cover_count_union (Measure.pi fun _ : Fin N=>μ) lam E C hsub hE

end ChaosF.Proofs
