module

public import ChaosF.Section9.Proofs.LngCShellLocal
public import ChaosF.Section9.Proofs.LngCShellMax

/-! Package the capacity and contact estimates on a single shell slab. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open S3 (Block Entries VisitTest)
open S9
open scoped BigOperators

/-- A capacity bound for all choices of targets supplies one admissible local weighted list. -/
theorem lngC_shell_cap_list {N k : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hN : 2 ≤ N) (P : Pm) (D : Block N) (hD : Physical D T pad f)
    (hpad : 0 < pad) (hend : D.t₀ + D.tf < T + pad) (H : Entries N)
    (U a b t K z : ℝ) (m₁ : ℕ) (ha : 0 ≤ a) (hb : a ≤ b) (ht : b ≤ t) (htf : t ≤ D.tf)
    (Q : Fin k → ℝ → Fin N → Prop) (hQ : ∀ e l, MeasurableSet {u | Q e u l})
    (hc : ∀ j : Fin k → Fin N, (∀ e, j e ∉ D.O) →
      (∑ e, ∫ u in a..min b (max a (entry D H (j e))), lngC_shell_piece D H U (Q e) (j e) u) ≤ K)
    (hK : 0 ≤ K) (τ : Fin k → VisitTest)
    (hok : ∀ e, lngC_ShellTubeOk (N := N) P z U m₁ (τ e))
    (hcov : ∀ i, i ∉ D.O → ∀ u ∈ Ioc a b, u ≤ entry D H i →
      ∀ l ∈ cur D H u, lngC_ShellContact D U u l i →
        (∃ e, Q e u l) ∧ ∀ e, Q e u l → lngC_ShellTubeHit P D U i (τ e) u) :
    ∃ (k' : ℕ) (τ' : Fin k' → VisitTest) (w : Fin k' → ℝ) (g : Fin N → Fin k' → ℝ → ℝ),
      (∀ e, 0 ≤ w e ∧ lngC_ShellTubeOk (N := N) P z U m₁ (τ' e)) ∧
      (∀ i, i ∉ D.O → ∀ e, IntegrableOn (g i e) (Ioc 0 t)) ∧
      (∀ i, i ∉ D.O → ∀ e, ∀ u ∈ Ioc 0 t, 0 ≤ g i e u) ∧
      (∀ i, i ∉ D.O → ∀ e, (∫ u in a..b, g i e u) ≤ w e) ∧
      (∀ i, i ∉ D.O → ∀ u ∈ Ioc a b, u ≤ entry D H i →
        lngC_shell D H U i u ≤ ∑ e, g i e u ∧
          ∀ e, 0 < g i e u → lngC_ShellTubeHit P D U i (τ' e) u) ∧
      ∑ e, w e ≤ K := by
  have htD : t ∈ Icc 0 D.tf := ⟨ha.trans (hb.trans ht), htf⟩
  have hint (i : Fin N) (e : Fin k) : IntegrableOn (lngC_shell_piece D H U (Q e) i) (Ioc 0 t) :=
    lngC_shell_piece_integrable D hD hN hpad hend H U (Q e) (hQ e) i htD
  obtain ⟨w, hw, hsum, hcap⟩ := lngC_shell_max D H U a b t K ha hb ht Q (fun i _ e => hint i e) hc hK
  let g (i : Fin N) (e : Fin k) (u : ℝ) :=
    if u ≤ entry D H i then lngC_shell_piece D H U (Q e) i u else 0
  refine ⟨k, τ, w, g, fun e => ⟨hw e, hok e⟩, ?_, ?_, hcap, ?_, hsum⟩
  · intro i _ e
    exact lngC_shell_cutoff_integrable (hint i e)
  · intro i _ e u _
    dsimp only [g]
    split_ifs
    · exact lngC_shell_piece_nonneg D H U (Q e) i u
    · exact le_rfl
  · intro i hi u hu hentry
    constructor
    · have hcover := lngC_shell_piece_cover D H U Q i u
        (fun l hl hc => (hcov i hi u hu hentry l hl hc).1)
      simpa only [g, if_pos hentry] using hcover
    · intro e hpos
      have hp : 0 < lngC_shell_piece D H U (Q e) i u := by
        simpa only [g, if_pos hentry] using hpos
      obtain ⟨l, hl, hcontact, hpiece, _⟩ := lngC_shell_piece_contact D H U (Q e) i u hp
      exact (hcov i hi u hu hentry l hl hcontact).2 e hpiece

end ChaosF.Proofs
