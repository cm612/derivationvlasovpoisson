module

public import ChaosF.Section9.Proofs.LngCShellAssemble
public import ChaosF.Section9.Proofs.LngCBudget

/-! Choose the local shell lists jointly and sum their individual weight budgets. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open S3 (Block Entries VisitTest sc eW)
open S9
open scoped BigOperators

/-- A uniform cap on the total weight of each slab gives the required shell budget. -/
lemma lngC_shell_slab_budget {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (P : Pm) (D : Block N) (H : Entries N) {n : ℕ} {t z U Cs L : ℝ}
    (hN : 2 ≤ N) (hD : Physical D T pad f) (hpre : Prefix D H Cs n t)
    (hz : 0 < z) (hU : 0 < U) (hL : 0 ≤ L) (hLv : 3 * L ≤ P.Lv N)
    (w : Fin (lngC_slabCount t (lngC_slabLen N z U)) → ℝ)
    (hw : ∀ j, w j ≤ L * (D.k * (charge N / D.ε) / U)) :
    ∑ j, w j ≤ P.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) := by
  have ht : t ∈ Icc 0 (2 * sc xT N) := ⟨hpre.1.2.1, hpre.1.2.2.1.trans hD.range.2⟩
  have hk : 0 ≤ D.k := (Nat.cast_nonneg _).trans hpre.2.1
  have hs : 0 ≤ charge N / D.ε :=
    div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (block_eps_pos D hN).le
  exact lngC_budget hN hz hU ht hk hs hL hLv w hw

/-- Independent local shell estimates may be chosen slab by slab before assembly. -/
theorem lngC_shell_local {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (P : Pm) (D : Block N) (H : Entries N) (n : ℕ) (t z U : ℝ) (m₁ : ℕ) (Cs : ℝ)
    (hN : 2 ≤ N) (hD : Physical D T pad f) (hpad : 0 < pad) (hend : D.t₀ + D.tf < T + pad)
    (hpre : Prefix D H Cs n t) (L : ℝ) (hz : 0 < z) (hU : 0 < U) (hL : 0 ≤ L) (hLv : 3 * L ≤ P.Lv N)
    (hlocal : ∀ j : Fin (lngC_slabCount t (lngC_slabLen N z U)),
      ∃ (k : ℕ) (τ : Fin k → VisitTest) (w : Fin k → ℝ) (g : Fin N → Fin k → ℝ → ℝ),
        (∀ e, 0 ≤ w e ∧ lngC_ShellTubeOk (N := N) P z U m₁ (τ e)) ∧
        (∀ i, i ∉ D.O → ∀ e, IntegrableOn (g i e) (Ioc 0 t)) ∧
        (∀ i, i ∉ D.O → ∀ e, ∀ u ∈ Ioc 0 t, 0 ≤ g i e u) ∧
        (∀ i, i ∉ D.O → ∀ e,
          (∫ u in (j.val : ℝ) * lngC_slabLen N z U..
            min t ((j.val : ℝ) * lngC_slabLen N z U + lngC_slabLen N z U), g i e u) ≤ w e) ∧
        (∀ i, i ∉ D.O → ∀ u ∈ Ioc ((j.val : ℝ) * lngC_slabLen N z U)
          (min t ((j.val : ℝ) * lngC_slabLen N z U + lngC_slabLen N z U)),
            u ≤ entry D H i → lngC_shell D H U i u ≤ ∑ e, g i e u ∧
              ∀ e, 0 < g i e u → lngC_ShellTubeHit P D U i (τ e) u) ∧
        ∑ e, w e ≤ L * (D.k * (charge N / D.ε) / U)) :
    ∃ (n' : ℕ) (τ' : Fin n' → VisitTest) (ω : Fin n' → ℝ),
      (∀ e, 0 ≤ ω e ∧ (∃ ζ : Phase, ‖ζ‖ ≤ (N : ℝ) ^ m₁ ∧
          (τ' e).path = fun u => (ζ.1 + u • ζ.2, ζ.2)) ∧
        0 ≤ (τ' e).start ∧ (τ' e).start + (τ' e).len ≤ 3 * sc xT N ∧
        (τ' e).len = sc (xT - z) N / max 1 U ∧ (τ' e).U = U ∧
        (τ' e).B = P.Lv N * (if logScale N ^ 4 * sc eW N ≤ U then sc (xT - 4 * z / 3 + eW) N
          else sc (xT - z) N * U / max 1 U)) ∧
      ∑ e, ω e ≤ P.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) ∧
      ∀ i, i ∉ D.O → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ entry D H i →
        shellB D H U t₁ t₂ i ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂,
          u ∈ Icc (τ' e).start ((τ' e).start + (τ' e).len) ∧
          ‖((τ' e).path u).1 - (D.γ u i).1‖ ≤ (τ' e).B ∧
          ‖((τ' e).path u).2 - (D.γ u i).2‖ ≤ P.Lv N * U), ω e := by
  choose k τ w g hok hg hn hcap hloc hw using hlocal
  have hm := lngC_shell_slab_budget P D H hN hD hpre hz hU hL hLv (fun j => ∑ e, w j e) hw
  exact lngC_shell_assemble P D H n t z U m₁ Cs hN hD hpad hend hpre k τ w hok hm
    (fun i j => g j i) (fun i hi j => hg j i hi) (fun i hi j => hn j i hi)
    (fun i hi j => hcap j i hi) (fun i hi j => hloc j i hi)

end ChaosF.Proofs
