module
public import ThermalChaos.Stop.Shared.MarkPairBound

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem sign_beta_bound (s : Sign) (β : ℝ) (hβ : 0<β) : |s.val*β|≤8*β := by
  cases s <;> simp [Sign.val,abs_of_nonneg hβ.le] <;> linarith

theorem marked_P_row (g : Geometry) (s : Sign) (β a Cρ : ℝ) (hβ : 0<β)
    (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ)
    (S : Finset (Fin N)) (u : Fin N→Position g)
    (hK : Measurable (hKernel g a N)) (hEven : ∀ z,hKernel g a N (-z)=hKernel g a N z)
    (C : ℝ) {m : ℕ}
    (hrow : ∀ u' : Fin N→Position g,
      ∫⁻ X,(if Rval g a X≤100 then ENNReal.ofReal (Real.exp ((s.val*β)*Dval g a ρ X)) else 0)
        ∂markedLaw g ρ m u'≤ENNReal.ofReal C) (hm : S.card=m) :
    ∫⁻ X,ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ S u≤ENNReal.ofReal C := by
  let P := fun X : Fin N→Position g=>ENNReal.ofReal (Pfun g s β a ρ X)
  have hmP : Measurable P := (Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal
  obtain ⟨u',he⟩ := markLawOn_prefix g Cρ ρ hρ S u P hmP
    (fun π X=>congrArg ENNReal.ofReal (Pfun_perm_of g s β a ρ X π hEven))
  change (∫⁻ X,P X ∂markLawOn g ρ S u)≤_
  rw [he,hm]
  have hP (X : Fin N→Position g) : P X=(if Rval g a X≤100 then ENNReal.ofReal (Real.exp ((s.val*β)*Dval g a ρ X)) else 0) := by
    unfold P Pfun
    split <;> simp
  simp_rw [hP]
  exact hrow u'

theorem marked_pair (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 3/2) (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → 
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, ∀ i j : Fin N, i < j →
        (k ≤ (i : ℕ) ∨ k ≤ (j : ℕ)) →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X *
            (if pairDist g X i j < q N then (q N / pairDist g X i j)^p else 0)) ∂markedLaw g ρ k x ≤
          ENNReal.ofReal (Ck * (q N)^3) := by
  classical
  obtain ⟨C₁,hC₁,n₁,h₁⟩ := hrow.2.2.1 (k+1)
  obtain ⟨C₂,hC₂,n₂,h₂⟩ := hrow.2.2.1 (k+2)
  obtain ⟨B,hB,hb⟩ := pairWeight_ball g hg Cρ p hp.1 (by linarith [hp.2]) hCρ
  let C := max C₁ C₂
  have hC : 0<C := hC₁.trans_le (le_max_left _ _)
  refine ⟨C*B,by positivity,max n₁ n₂,?_⟩
  intro ρ hρ N hN hN2 hk x i j hij hfree
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨hK,hEven⟩ := hKernel_meas_even g hg a hrow.1 hrow.2.1 N
  let P := fun X : Fin N→Position g=>ENNReal.ofReal (Pfun g s β a ρ X)
  let W := fun x y : Position g=>ENNReal.ofReal (pairWeight g N p x y)
  let f := fun X : Fin N→Position g=>P X*W (X i) (X j)
  have hmP : Measurable P := (Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal
  have hmW : Measurable (Function.uncurry W) := (pairWeight_meas g N p).ennreal_ofReal
  have hrowOn (S : Finset (Fin N)) (u : Fin N→Position g) (hS : S.card=k+1∨S.card=k+2) :
      ∫⁻ X,P X ∂markLawOn g ρ S u≤ENNReal.ofReal C := by
    have hSN : S.card≤N := by simpa using Finset.card_le_univ S
    rcases hS with h|h
    · exact (marked_P_row g s β a Cρ hβ ρ hρ N S u hK hEven C₁
        (fun u'=>h₁ ρ hρ N ((le_max_left _ _).trans hN) (h ▸ hSN) u' (s.val*β) (sign_beta_bound s β hβ)) h).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (marked_P_row g s β a Cρ hβ ρ hρ N S u hK hEven C₂
        (fun u'=>h₂ ρ hρ N ((le_max_right _ _).trans hN) (h ▸ hSN) u' (s.val*β) (sign_beta_bound s β hβ)) h).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hjfree : k≤(j:ℕ) := hfree.elim (fun h=>h.trans (Fin.le_iff_val_le_val.mp hij.le)) id
  let S := Finset.univ.filter (fun l : Fin N=>(l:ℕ)<k)
  have hS : S.card=k := by unfold S; rw [Fin.card_filter_val_lt,min_eq_right hk]
  have hSj : j∉S := by simp [S,not_lt.mpr hjfree]
  have hmark : markLawOn g ρ S x=markedLaw g ρ k x := by
    unfold markLawOn markedLaw
    congr 1
    funext l
    simp [S]
  have hnonneg (X : Fin N→Position g) : 0≤Pfun g s β a ρ X := by unfold Pfun;split <;> positivity
  have he (X : Fin N→Position g) :
      ENNReal.ofReal (Pfun g s β a ρ X*(if pairDist g X i j<q N then (q N/pairDist g X i j)^p else 0))=f X := by
    rw [ENNReal.ofReal_mul (hnonneg X)]
    rfl
  simp_rw [he]
  rw [←hmark]
  have hgoal : (∫⁻ X,f X ∂markLawOn g ρ S x) ≤ ENNReal.ofReal C * ENNReal.ofReal (B*(q N)^3) := by
    by_cases hSi : i∈S
    · have hcard : (insert j S).card=k+1 := by rw [Finset.card_insert_of_notMem hSj,hS]
      exact mark_pair_one_free g Cρ ρ hρ P W hmP hmW _ _ i j hij.ne S x hSi hSj
        (fun u=>hrowOn _ u (Or.inl hcard)) (hb ρ hρ N hN2)
    · have hj' : j∉insert i S := by simp [hij.ne.symm,hSj]
      have hcard : (insert j (insert i S)).card=k+2 := by rw [Finset.card_insert_of_notMem hj',Finset.card_insert_of_notMem hSi,hS]
      exact mark_pair_two_free g Cρ ρ hρ P W hmP hmW _ _ i j hij.ne S x hSi hSj
        (fun u=>hrowOn _ u (Or.inr hcard)) (hb ρ hρ N hN2)
  rw [←ENNReal.ofReal_mul hC.le,←mul_assoc] at hgoal
  exact hgoal

end ThermalChaos.StopProofs
