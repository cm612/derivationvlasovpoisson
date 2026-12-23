module

public import CoulombCutoff.Long.S4Pair.ShortAverageAnchoredCap
public import CoulombCutoff.Long.S4Pair.ShortAverageCentreIncrements

/-! Separate the one-body centring charge from the two-body shell caps,
before assembling the totalized differentiated remainder. -/

@[expose] public section

namespace CoulombCutoff

/-- The actual centred primitives admit separate singular and centring
majorants at the same shell radius and with a common datum-dependent constant.
The local gradient caps for the singular part are not applied to the
centred primitive itself. -/
theorem shortAvg_centered_anchored_shell : CapShell fun N σ C e t l k z z' =>
    let r := shellScaleLong e.β N k
    let Q := e.shellKernelLong N k
    let P := fun a => e.ctx.primPQ Q N l t a z'
    let B := |e.ctx.primBQ Q N l t z z'|
    let Bu := |e.ctx.primBUncQ Q N l t z z'|
    let V := visitTimeR e.ctx (3*r) l t z z'
    let Λ := C * lScale N ^ σ
    0 ≤ C ∧ B ≤ Bu + Λ*r/N ∧
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
      (∀ x : Pos, ‖x-z.1‖ < r/2 → |P (x,z.2) - P z| ≤ (X+Λ*l*r/N)*‖x-z.1‖) ∧
      (∀ v : Pos, ‖v-z.2‖ < r/2 → |P (z.1,v) - P z| ≤ (Y+Λ*l*r/N)*‖v-z.2‖) ∧
      X + l⁻¹*Y ≤ Λ/(N*r^2) ∧
      (r ≤ 2*l → X + l⁻¹*Y ≤ Λ/(N*r^2*angleBr (z.2-z'.2))) ∧
      X ≤ Λ*V/(N*r^3) ∧ Y ≤ Λ*(r+l)*V/(N*r^3) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CA, NA, HA⟩ := shortAvg_anchored_shell ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CB, NB, HB⟩ := cap_centre_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CP, NP, HP⟩ := shortAvg_centre_increments ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  let C := max CA (max CB CP)
  refine ⟨C, max NA (max NB NP), ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
  let r := shellScaleLong β N k
  let Q := e.shellKernelLong N k
  let P := fun w => e.ctx.primPQ Q N l t w z'
  let Pu := fun w => e.ctx.primPUncQ Q N l t w z'
  let B := e.ctx.primBQ Q N l t z z'
  let Bu := e.ctx.primBUncQ Q N l t z z'
  let V := visitTimeR e.ctx (3*r) l t z z'
  have hCA : CA ≤ C := le_max_left _ _
  have hCB : CB ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCP : CP ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hNA := (le_max_left NA (max NB NP)).trans hN
  have hNB := ((le_max_left NB NP).trans (le_max_right NA (max NB NP))).trans hN
  have hNP := ((le_max_right NB NP).trans (le_max_right NA (max NB NP))).trans hN
  have hN1 : 1 ≤ N := (by decide : 1 ≤ 2).trans hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < r := shellScaleLong_pos β hN1 k
  obtain ⟨hl0, _, _⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hLs := capAux_lScale_rpow_nonneg N σ
  obtain ⟨hCA0, X, Y, hX, hY, hx, hy, hbase, hfast, hXV, hYV⟩ :=
    HA f φ N Kε ob hS hNA t ht l hl k hk z z'
  have hV : 0 ≤ V := by
    unfold V visitTimeR
    exact ENNReal.toReal_nonneg
  have hinc := HP f φ N Kε ob hS hNP t ht l hl k hk z z'
  have hcent := HB f φ N Kε ob hS hNB t ht l hl k hk z z'
  change |P z - Pu z| + l*|B-Bu| ≤ CB*lScale N^σ*l*r/N at hcent
  have hBdiff : |B-Bu| ≤ C*lScale N^σ*r/N := by
    apply (le_of_mul_le_mul_left ?_ hl0)
    calc l*|B-Bu| ≤ CB*lScale N^σ*l*r/N := by linarith [abs_nonneg (P z - Pu z)]
      _ ≤ C*lScale N^σ*l*r/N := by gcongr
      _ = l*(C*lScale N^σ*r/N) := by ring
  have hBsum : |B| ≤ |Bu| + C*lScale N^σ*r/N := by
    calc |B| = |Bu+(B-Bu)| := by congr 1 <;> ring
      _ ≤ |Bu| + |B-Bu| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl hBdiff
  have hadd (w : Phase) (d A : ℝ) (hd : 0 ≤ d)
      (h1 : |Pu w-Pu z| ≤ A*d)
      (h2 : |(P w-Pu w)-(P z-Pu z)| ≤ CP*lScale N^σ*l*r/N*d) :
      |P w-P z| ≤ (A+C*lScale N^σ*l*r/N)*d := by
    rw [show P w-P z = (Pu w-Pu z)+((P w-Pu w)-(P z-Pu z)) by ring]
    calc _ ≤ |Pu w-Pu z|+|(P w-Pu w)-(P z-Pu z)| := abs_add_le _ _
      _ ≤ A*d + CP*lScale N^σ*l*r/N*d := add_le_add h1 h2
      _ ≤ A*d + C*lScale N^σ*l*r/N*d := by gcongr
      _ = _ := by ring
  refine ⟨hCA0.trans hCA, hBsum, X, Y, hX, hY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hs
    exact hadd (x,z.2) _ X (norm_nonneg _) (hx x hs) (hinc.1 x)
  · intro v hs
    exact hadd (z.1,v) _ Y (norm_nonneg _) (hy v hs) (hinc.2 v)
  · exact hbase.trans (by gcongr)
  · intro hs
    have hW : 0 < angleBr (z.2-z'.2) := by unfold angleBr; positivity
    exact (hfast hs).trans (by gcongr)
  · exact hXV.trans (by gcongr)
  · exact hYV.trans (by gcongr)


/-- Once the acceleration factors are inserted, each centred shell
contributes a one-body charge proportional to its radius. This is the
summable charge used by `shortAvg_centre_sum`. -/
theorem shortAvg_weighted_centre_charge {N m r M Λ B Bu X Y b e : ℝ}
    (hN : 0 < N) (hm : 0 ≤ m) (hm1 : m ≤ 1) (hr : 0 ≤ r)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hMm : m*M ≤ 1)
    (hb : b ≤ m*M) (he : e ≤ M) (hB : B ≤ Bu + Λ*r/N) :
    B + (X+Λ*m*r/N)*b + (Y+Λ*m*r/N)*e ≤
      (Bu+X*b+Y*e) + 3*Λ*r/N := by
  let K := Λ*r/N
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmM0 : 0 ≤ m*M := mul_nonneg hm hM
  have hmb : m*b ≤ 1 := by
    calc m*b ≤ m*(m*M) := mul_le_mul_of_nonneg_left hb hm
      _ ≤ m*M := mul_le_of_le_one_left hmM0 hm1
      _ ≤ 1 := hMm
  have hme : m*e ≤ 1 := (mul_le_mul_of_nonneg_left he hm).trans hMm
  have hbK := mul_le_mul_of_nonneg_left hmb hK
  have heK := mul_le_mul_of_nonneg_left hme hK
  calc
    _ = B + X*b + Y*e + K*(m*b) + K*(m*e) := by dsimp [K]; ring
    _ ≤ (Bu+K) + X*b + Y*e + K*1 + K*1 :=
      add_le_add (add_le_add (add_le_add (add_le_add hB le_rfl) le_rfl) hbK) heK
    _ = _ := by dsimp [K]; ring

end CoulombCutoff
