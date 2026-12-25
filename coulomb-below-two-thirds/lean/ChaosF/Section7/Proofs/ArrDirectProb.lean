module

public import ChaosF.Section7.Proofs.ArrDirectFactor
public import ChaosF.Section7.Proofs.StgBdyZ

/-! # The three regimes for disjoint boundary tuples -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

def arr_DValid (N : ℕ) (F : Pred) (p : arr_Scales) : Prop :=
  p.1.1 ∈ Icc (F.E.ε N) (scRho N) ∧ scBf N/4 ≤ p.1.2 ∧ scRdir N ≤ p.2.1 ∧ 0 < p.2.2

def arr_DProb {N n : ℕ} (F : Pred) (L : Restart N) (b : Bool) (κ : ℝ)
    (X : (Fin (n+2) → Phase) → ℝ) (p : arr_Scales) (M C : ℝ) : Prop :=
  ∀ k : ℕ, productLaw F.E.f (L.I.from' b) N (stg_zbad (arr_DHit F L b κ X p) k) ≤
    ENNReal.ofReal ((C * arr_DMass N p M)^k / (k.factorial:ℝ))

theorem arr_dprob_of_le {N n : ℕ} {F : Pred} {L : Restart N} {b : Bool} {κ : ℝ}
    {X : (Fin (n+2) → Phase) → ℝ} {p : arr_Scales} {M C B : ℝ} (hb : 0 ≤ B)
    (h : B ≤ C * arr_DMass N p M)
    (he : ∀ k : ℕ, productLaw F.E.f (L.I.from' b) N (stg_zbad (arr_DHit F L b κ X p) k) ≤
      ENNReal.ofReal (B^k / (k.factorial:ℝ))) : arr_DProb F L b κ X p M C := by
  intro k
  exact (he k).trans (ENNReal.ofReal_le_ofReal (by gcongr))

theorem arr_dvalid_pos {N : ℕ} (hn : 2 ≤ N) {F : Pred} {p : arr_Scales}
    (hp : arr_DValid N F p) :
    0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn' _
  have hr : 0 < scRdir N := by unfold scRdir scRf powScale; positivity
  exact ⟨(show 0 < F.E.ε N from Real.rpow_pos_of_pos hn' _).trans_le hp.1.1,
    (by positivity : 0 < scBf N/4).trans_le hp.2.1,hr.trans_le hp.2.2.1,hp.2.2.2⟩

theorem arr_factor_bound {N n : ℕ} {μ : Measure Phase} {X : (Fin (n+2) → Phase) → ℝ}
    {M t B : ℝ} (hx : arr_DFactor N μ X M) (ht : 0 < t)
    {V : Set (Fin 2 → Phase)} (hv : MeasurableSet V)
    (hm : (N:ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => μ) V ≤ ENNReal.ofReal B) :
    (N : ℝ≥0∞)^(n+2) * (Measure.pi fun _ : Fin (n+2) => μ)
      {w | ![w 0,w 1] ∈ V ∧ t ≤ X w} ≤ ENNReal.ofReal (M/t*B) := by
  rw [ENNReal.ofReal_mul (div_nonneg hx.1 ht.le)]
  exact ((hx.2 t ht).2.2 V hv).trans (mul_le_mul_of_nonneg_left hm bot_le)

end ChaosF.Proofs
