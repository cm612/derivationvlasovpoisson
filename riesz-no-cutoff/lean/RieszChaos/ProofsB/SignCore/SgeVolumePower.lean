module

public import RieszChaos.ProofsB.SignCore.SgeMixedPower
public import RieszChaos.ProofsB.SignCore.SgeJets

/-! # Conversion of a small function and bounded high derivatives to weighted jets -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped ContDiff

theorem sge_power_order (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (V : Set (ι × κ → ℝ)), IsOpen V → ∀ f : (ι × κ → ℝ) → ℝ,
        ContDiffOn ℝ ∞ f V → ∀ x, closedBall x R ⊆ V →
        (∀ z ∈ V, |f z| ≤ B * (N:ℝ)^(-1000:ℝ)) →
        (∀ j, 0 < j → j ≤ 3*k → ∀ z ∈ V, ∀ a : Fin j → ι × κ,
          |iteratedFDeriv ℝ j f z (fun i => Pi.single (a i) 1)| ≤ B) →
        ∀ a : Fin k → ι × κ,
          |iteratedFDeriv ℝ k f x (fun i => Pi.single (a i) 1)| ≤ C * (N:ℝ)^(-500:ℝ) := by
  cases k with
  | succ k => exact sge_mixed_power ι κ (by omega) hB hR
  | zero =>
    refine ⟨B,hB,?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN V _ f _ x hx hb _ a
    have he := hb x (hx (mem_closedBall_self hR.le))
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    simpa using he.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-1000:ℝ) ≤ -500)) hB)

theorem sge_volume_power (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : ℕ) {B : ℝ} (hB : 0 ≤ B) {R : ℝ} (hR : 0 < R) :
    ∃ N₀ : ℕ, ∀ {P : Type} (N : P → ℕ), (∀ p, N₀ ≤ N p) →
      ∀ (U V : P → Set (ι × κ → ℝ)),
        (∀ p, IsOpen (V p)) → (∀ p, ∀ x ∈ U p, closedBall x R ⊆ V p) →
      ∀ (W : P → Finset ι → (ι × κ → ℝ) → ℝ) (β : P → ℝ) (e : ι),
        (∀ p, ∀ x ∈ U p, ∀ E : Finset ι, (N p:ℝ)^(-500:ℝ) ≤ β p * W p (insert e E) x) →
      ∀ f : P → (ι × κ → ℝ) → ℝ, (∀ p, ContDiffOn ℝ ∞ (f p) (V p)) →
        (∀ p, ∀ z ∈ V p, |f p z| ≤ B * (N p:ℝ)^(-1000:ℝ)) →
        (∀ j, 0 < j → j ≤ 3*M → ∀ p, ∀ z ∈ V p, ∀ a : Fin j → ι × κ,
          |iteratedFDeriv ℝ j (f p) z (fun i => Pi.single (a i) 1)| ≤ B) →
        SgeJets U W β M {e} f := by
  choose C hC h using fun k => sge_power_order ι κ k hB hR
  have hall := (Filter.eventually_all_finset (Finset.range (M+1))).2 (fun k _ => h k)
  obtain ⟨n,hn⟩ := eventually_atTop.1 hall
  refine ⟨n,?_⟩
  intro P N hN U V ho hx W β e hw f hf hb hj
  refine ⟨fun p => (hf p).mono (fun x hx' => hx p x hx' (mem_closedBall_self hR.le)), ?_⟩
  intro k hk a
  refine ⟨C k,hC k,fun p x hm => ?_⟩
  have ht := hn (N p) (hN p) k (Finset.mem_range.mpr (by omega)) (V p) (ho p)
    (f p) (hf p) x (hx p x hm) (hb p) (fun j h1 h2 => hj j h1 (by omega) p) a
  rw [mul_assoc, Finset.singleton_union]
  exact ht.trans (mul_le_mul_of_nonneg_left (hw p x hm _) (hC k))

#print axioms sge_power_order
#print axioms sge_volume_power
end RieszChaos.ProofsB
