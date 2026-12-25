module
public import ChaosF.Section5.Proofs.CentralRowActual

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

noncomputable def centralRowG {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ) (i : Fin N) :=
  min 1 (rowU a ell tc i)

noncomputable def centralRowH {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ) (R : Fin N→ℝ) (i : Fin N) :=
  min 1 (R i/ell)+F1 (rowU a ell tc i)

/-- A directed good-pair price. Its H part is the remainder and
cubes test, its D and Z cross terms the cubes and rare tests. -/
noncomputable def centralGoodPrice {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ)
    (R : Fin N→ℝ) (i j : Fin N) : ℝ :=
  centralRowH a ell tc R i+
    rowD a ell tc i*(centralRowG a ell tc i+centralRowG a ell tc j+rowZ a ell tc j)+rowB a ell tc i

theorem central_edge_nonneg {N : ℕ} (a : Fin N→Fin N→Phase) (ell : ℝ) (i k : Fin N) :
    0≤edgeD a ell i k := by unfold edgeD; positivity

theorem central_row_nonneg {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (i : Fin N) :
    0≤rowD a ell tc i ∧ 0≤rowZ a ell tc i ∧ 0≤rowB a ell tc i ∧ 0≤rowU a ell tc i := by
  obtain ⟨hD,hZ,hB⟩ := central_row_cap_sum a hell i (tc:=tc)
  rw [←hD,←hZ,←hB]
  exact ⟨sum_nonneg fun k _=>sq_nonneg _,sum_nonneg fun k _=>central_cap_nonneg _,
    sum_nonneg fun k _=>mul_nonneg (sq_nonneg _) (sum_nonneg fun l _=>central_cap_nonneg _),by unfold rowU; positivity⟩

theorem central_rowD_le_Z {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (i : Fin N) :
    rowD a ell tc i≤rowZ a ell tc i := by
  obtain ⟨hD,hZ,_⟩ := central_row_cap_sum a hell i (tc:=tc)
  rw [←hD,←hZ]
  exact sum_le_sum fun k _=>by rw [pow_two]; exact mul_le_of_le_one_right (central_cap_nonneg _) (central_cap_le_one _)

theorem central_rowD_le_card {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (i : Fin N) :
    rowD a ell tc i≤((edges a tc i).card:ℝ) := by
  obtain ⟨hD,_,_⟩ := central_row_cap_sum a hell i (tc:=tc)
  rw [←hD]
  calc _ ≤ ∑ _k∈edges a tc i,(1:ℝ) := sum_le_sum fun k _=>pow_le_one₀ (central_cap_nonneg _) (central_cap_le_one _)
       _ = _ := by simp

theorem central_rowG_cubic {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (i : Fin N) :
    (centralRowG a ell tc i)^3≤F1 (rowU a ell tc i) := by
  let u := rowU a ell tc i
  have hu : 0≤u := (central_row_nonneg a hell i (tc:=tc)).2.2.2
  change (min 1 u)^3≤min u (u^3)
  by_cases h : u≤1
  · have hpow : u^3≤u := by rw [pow_succ]; exact mul_le_of_le_one_left hu (pow_le_one₀ hu h)
    rw [min_eq_right h,min_eq_right hpow]
  · have h' : 1≤u := le_of_not_ge h
    rw [min_eq_left h',one_pow]
    exact le_min h' (one_le_pow₀ h')

theorem central_good_price_nonneg {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell)
    (R : Fin N→ℝ) (i j : Fin N) (hi : 0≤R i) :
    0≤centralGoodPrice a ell tc R i j := by
  obtain ⟨hD,hZ,hB,hu⟩ := central_row_nonneg a hell i (tc:=tc)
  obtain ⟨hD',hZ',hB',hu'⟩ := central_row_nonneg a hell j (tc:=tc)
  unfold centralGoodPrice centralRowH centralRowG F1
  positivity

end ChaosF.Proofs
