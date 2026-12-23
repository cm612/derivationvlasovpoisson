module

public import CoulombCutoff.Long.S4Pair.ShortAverageCenteredShell
public import CoulombCutoff.Long.S4Pair.ShortAverageVerySlow
public import CoulombCutoff.Long.S4Pair.ShortAverageShell
public import CoulombCutoff.Long.S4Pair.ShortAverageFar
public import CoulombCutoff.Long.S4Pair.ShortAverageRemainderShells

/-! Use one actual centred shell majorant in both the pointwise graph bound
and the time-integrated heavy-pair bound. The minimum is taken before the
totalized gradient, not after restricting to differentiability points. -/

@[expose] public section

namespace CoulombCutoff
open Filter
open scoped Topology

/-- The two upper slopes may be clipped independently in each coordinate.
The two-body part of the clipped cap is bounded both by the graph cost
and by the visit-weighted cost of the actual medium pair. -/
theorem shortAvg_mixed_pair_cap {N m r M Λ B Bu B₀ B₁ X₀ X₁ Y₀ Y₁ b e : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hr : 0 < r)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hmM : m*M ≤ 1) (hsc : m^2*M ≤ r)
    (hb0 : 0 ≤ b) (he0 : 0 ≤ e) (hb : b ≤ m*M) (he : e ≤ M)
    (hBu0 : 0 ≤ Bu) (hB : B ≤ Bu + Λ*r/N) (hB₀ : Bu ≤ B₀) (hB₁ : Bu ≤ B₁)
    (hX₀ : 0 ≤ X₀) (hX₁ : 0 ≤ X₁) (hY₀ : 0 ≤ Y₀) (hY₁ : 0 ≤ Y₁)
    (hgraphB : m*B₀ ≤ Λ/(N*r)) (hgraphG : X₀ + m⁻¹*Y₀ ≤ Λ/(N*r^2)) :
    let C := Λ*r/N
    let F := min B₀ B₁ + min X₀ X₁ * b + min Y₀ Y₁ * e
    B ≤ min B₀ B₁ + C ∧
    0 ≤ F ∧
    (min B₀ B₁+C) + (min X₀ X₁ + m*C)*b + (min Y₀ Y₁ + m*C)*e ≤ F+3*C ∧
    F ≤ 2*Λ/(N*m*r) ∧ F ≤ B₁+X₁*b+Y₁*e := by
  dsimp only
  have hC : 0 ≤ Λ*r/N := by positivity
  have hBmin := le_min hB₀ hB₁
  have hpos : 0 ≤ min B₀ B₁ + min X₀ X₁ * b + min Y₀ Y₁ * e :=
    add_nonneg (add_nonneg (hBu0.trans hBmin) (mul_nonneg (le_min hX₀ hX₁) hb0))
      (mul_nonneg (le_min hY₀ hY₁) he0)
  have hcB : B ≤ min B₀ B₁ + Λ*r/N := hB.trans (add_le_add hBmin le_rfl)
  have hclip := shortAvg_weighted_centre_charge (B := min B₀ B₁+Λ*r/N)
    (Bu := min B₀ B₁) (X := min X₀ X₁) (Y := min Y₀ Y₁)
    hN hm.le hm1 hr.le hM hΛ hmM hb he le_rfl
  refine ⟨hcB, hpos, ?_, ?_, ?_⟩
  · convert hclip using 1 <;> ring
  · refine le_trans (add_le_add (add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hb0))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) he0)) ?_
    exact shortAvg_twoBody_pairCap_noGain hN hm hr hΛ hM hX₀ hY₀ hb he hgraphB hgraphG hsc
  · exact add_le_add (add_le_add (min_le_right _ _)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hb0))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) he0)

/-- Two anchored increment estimates with the same centering slope can
be combined before summing over shells. -/
theorem shortAvg_mixed_increment {a c d x y : ℝ}
    (hx : a ≤ (x+c)*d) (hy : a ≤ (y+c)*d) :
    a ≤ (min x y+c)*d := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

set_option maxHeartbeats 800000 in
/-- The absolute local B cap used by the clipped far/fast row. It includes
no speed factor and remains useful off the medium-speed regime. -/
theorem shortAvg_local_B_cap : CapShell fun N σ C e t l k z z' =>
    let r := shellScaleLong e.β N k
    let V := visitTimeR e.ctx (3*r) l t z z'
    |e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| ≤
      C*lScale N^σ*V/(N*l*r^2) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1/2) (by norm_num)
  refine ⟨16 * (|C₀|+1)*|Cs (σ/42)|, N₄, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
  let r := shellScaleLong β N k
  let C := |Cs (σ/42)| * lScale N ^ σ
  let AQ := 4*(|C₀|+1)
  obtain ⟨hsh, -, -, -, -, -, hsc, -, -⟩ := henv f φ N Kε ob hS
  have hN1 : 1 ≤ N := (by decide : 1 ≤ 2).trans hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hl1 := hlτ.trans (hN₄ N hN)
  have hr : 0 < r := shellScaleLong_pos β hN1 k
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  have hQ := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb (x : Pos) : ‖e.shellKernelLong N k x‖ ≤ AQ/r^2 := by
    by_cases hx : ‖x‖ ≤ 2*r
    · exact (hQ x).1 hx
    · rw [(hQ x).2 (not_le.1 hx), norm_zero]
      dsimp [AQ]; positivity
  have hW : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.sctx.relPos t s z z'‖ ≤ 3*r →
      ‖e.vctx.ψ (t+s) (e.vctx.pathAt t s z) -
        e.vctx.ψ (t+s) (e.vctx.pathAt t s z')‖ ≤ 2*C := by
    intro s hs _
    have hs' : t+s ∈ Set.Icc (-1 : ℝ) (T+1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have hψ (w : Phase) : ‖e.vctx.ψ (t+s) w‖ ≤ C :=
      (capAux_score_bounds (hsc (σ/42) (by positivity) (t+s) hs') w).1
    exact (norm_sub_le _ _).trans (by linarith [hψ (e.vctx.pathAt t s z), hψ (e.vctx.pathAt t s z')])
  have hB := shortAvg_uncentred_shell (c := e.vctx) hsh.vctx.char hN1 hl0 hr
    (show 0 ≤ 2*C by positivity) hQb (fun x hx => (hQ x).2 hx) z z' hW
  have hh := (le_add_of_nonneg_left (abs_nonneg (e.ctx.primPUncQ
    (e.shellKernelLong N k) N l t z z'))).trans hB
  rw [← le_div_iff₀' hl0] at hh
  refine hh.trans_eq ?_
  change (N : ℝ)⁻¹ * (2 * (2*C) * AQ / r^2 *
    visitTimeR e.ctx (3*r) l t z z') / l =
      16 * (|C₀|+1) * |Cs (σ/42)| * lScale N^σ *
        visitTimeR e.ctx (3*r) l t z z' / ((N : ℝ)*l*r^2)
  dsimp only [AQ, C]
  field_simp
  <;> ring


set_option maxHeartbeats 1600000 in
/-- Simultaneous bounds on the actual pair, with one coefficient. In
particular the B bounds and the anchored slopes no longer require separate
choices of the constant at different points in a deterministic time block. -/
theorem shortAvg_actual_shell_caps : CapShell fun N σ C e t l k z z' =>
    let r := shellScaleLong e.β N k
    let Q := e.shellKernelLong N k
    let P := fun a => e.ctx.primPQ Q N l t a z'
    let B := |e.ctx.primBQ Q N l t z z'|
    let Bu := |e.ctx.primBUncQ Q N l t z z'|
    let u := ‖z.2-z'.2‖
    let V := visitTimeR e.ctx (3*r) l t z z'
    let Λ := C*lScale N^σ
    0 ≤ C ∧ B ≤ Bu+Λ*r/N ∧
    Bu ≤ Λ/(N*l*r*angleBr (z.2-z'.2)) ∧ Bu ≤ Λ*V/(N*l*r^2) ∧
    (∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
      (∀ x : Pos, ‖x-z.1‖ < r/2 → |P (x,z.2)-P z| ≤ (X+Λ*l*r/N)*‖x-z.1‖) ∧
      (∀ v : Pos, ‖v-z.2‖ < r/2 → |P (z.1,v)-P z| ≤ (Y+Λ*l*r/N)*‖v-z.2‖) ∧
      X+l⁻¹*Y ≤ Λ/(N*r^2) ∧
      (r ≤ 2*l → X+l⁻¹*Y ≤ Λ/(N*r^2*angleBr (z.2-z'.2))) ∧
      X ≤ Λ*V/(N*r^3) ∧ Y ≤ Λ*(r+l)*V/(N*r^3)) ∧
    (r ≤ u →
      Bu ≤ Λ*(u/(N*l*r^2))*V ∧
      (∀ x : Pos, ‖x-z.1‖ < r/2 →
        |P (x,z.2)-P z| ≤ (Λ*((1/r^2+u/r^3)/N)*V+Λ*(l*r/N))*‖x-z.1‖) ∧
      (∀ v : Pos, ‖v-z.2‖ < r/2 →
        |P (z.1,v)-P z| ≤ (Λ*((1/r^2+l*u/r^3)/N)*V+Λ*(l*r/N))*‖v-z.2‖)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CA, NA, HA⟩ := shortAvg_centered_anchored_shell ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CB, NB, HB⟩ := cap_P_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CL, NL, HL⟩ := shortAvg_local_B_cap ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CS, NS, HS⟩ := shortAvg_speed_shell ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  let C := max (max CA CB) (max CL CS)
  refine ⟨C, max (max NA NB) (max NL NS), ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
  let r := shellScaleLong β N k
  have hNA := ((le_max_left NA NB).trans (le_max_left (max NA NB) (max NL NS))).trans hN
  have hNB := ((le_max_right NA NB).trans (le_max_left (max NA NB) (max NL NS))).trans hN
  have hNL := ((le_max_left NL NS).trans (le_max_right (max NA NB) (max NL NS))).trans hN
  have hNS := ((le_max_right NL NS).trans (le_max_right (max NA NB) (max NL NS))).trans hN
  have hCA : CA ≤ C := (le_max_left CA CB).trans (le_max_left _ _)
  have hCB : CB ≤ C := (le_max_right CA CB).trans (le_max_left _ _)
  have hCL : CL ≤ C := (le_max_left CL CS).trans (le_max_right _ _)
  have hCS : CS ≤ C := (le_max_right CL CS).trans (le_max_right _ _)
  have hN1 : 1 ≤ N := (by decide : 1 ≤ 2).trans hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < r := shellScaleLong_pos β hN1 k
  have hl0 := (capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl).1
  have hAngle : 0 < angleBr (z.2-z'.2) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_angleBr _)
  have hLs := capAux_lScale_rpow_nonneg N σ
  have hV : 0 ≤ visitTimeR e.ctx (3*r) l t z z' := ENNReal.toReal_nonneg
  have hU : 0 ≤ ‖z.2-z'.2‖ := norm_nonneg _
  obtain ⟨hCA0, hcent, X, Y, hX, hY, hx, hy, hbase, hfast, hXV, hYV⟩ :=
    HA f φ N Kε ob hS hNA t ht l hl k hk z z'
  have hB := HB f φ N Kε ob hS hNB t ht l hl k hk z z'
  have hlocal := HL f φ N Kε ob hS hNL t ht l hl k hk z z'
  dsimp only
  refine ⟨hCA0.trans hCA, hcent.trans (by gcongr), ?_, hlocal.trans (by gcongr),
    ⟨X, Y, hX, hY, ?_, ?_, hbase.trans (by gcongr), ?_, hXV.trans (by gcongr),
      hYV.trans (by gcongr)⟩, ?_⟩
  · apply (le_div_iff₀ (show (N : ℝ)*l*r*angleBr (z.2-z'.2) > 0 by positivity)).2
    have hB' : l*|e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| ≤
        CB*lScale N^σ/(N*r*angleBr (z.2-z'.2)) :=
      (le_add_of_nonneg_left (abs_nonneg (e.ctx.primPUncQ (e.shellKernelLong N k)
        N l t z z'))).trans hB
    apply le_trans ?_ (mul_le_mul_of_nonneg_right hCB hLs)
    have hh := (le_div_iff₀ (show (N : ℝ)*r*angleBr (z.2-z'.2) > 0 by positivity)).1 hB'
    convert hh using 1 <;> ring
  · intro x hs
    exact (hx x hs).trans (by gcongr)
  · intro v hs
    exact (hy v hs).trans (by gcongr)
  · intro h
    exact (hfast h).trans (by gcongr)
  · intro h
    obtain ⟨hB', hx', hy'⟩ := HS f φ N Kε ob hS hNS t ht l hl k hk z z' h
    exact ⟨hB'.trans (by gcongr), fun x hs => (hx' x hs).trans (by gcongr),
      fun v hs => (hy' v hs).trans (by gcongr)⟩

/-- Symmetric row envelope after partitioning shifted pairs. The far/fast
term always uses the original marks; the very-slow term uses shifted marks
and vanishes when the shifted inner window has zero visit duration. -/
noncomputable def shortAvgOriginalAndSlowRow (c : AvgCtx) {N : ℕ}
    (Z Zs : Config N) (t m r R U S ε M Λ : ℝ) (i j : Fin N) : ℝ :=
  min (shortAvgClipCoeff N m r M Λ * visitTimeR c (4*r) m t (Z i) (Z j))
    (2*Λ/(N*m*R) + 2*Λ/(N*m*ε*U)) +
  if r < R ∧ ‖(Zs i).2-(Zs j).2‖ ≤ S ∧
      0 < visitTimeR c (3*r) m t (Zs i) (Zs j) then 2*Λ/(N*m*r) else 0

theorem shortAvgOriginalAndSlowRow_symm (c : AvgCtx) {N : ℕ}
    (Z Zs : Config N) (t m r R U S ε M Λ : ℝ) (i j : Fin N) :
    shortAvgOriginalAndSlowRow c Z Zs t m r R U S ε M Λ i j =
      shortAvgOriginalAndSlowRow c Z Zs t m r R U S ε M Λ j i := by
  unfold shortAvgOriginalAndSlowRow
  rw [shortAvg_visitTime_symm c (4*r) m t (Z i) (Z j),
    shortAvg_visitTime_symm c (3*r) m t (Zs i) (Zs j),
    norm_sub_rev (Zs i).2 (Zs j).2]

/-- Partition an already weighted two-body cost at the *same* marks
used to construct its slopes. The original-mark row is used even on the
far branch; only near, non-slow and non-fast pairs enter the block graph. -/
theorem shortAvg_classify_pair {N m r R U S ε M Λ V V' W f g : ℝ}
    {u : Pos} (hW : W = angleBr u)
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε)
    (hU : 0 < U) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hV' : 0 ≤ V')
    (hV : V ≤ V') (hRm : R ≤ m) (hεr : ε ≤ r) (hsc : m^2*M ≤ r)
    {B X Y b e : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hb : b ≤ m*M) (he : e ≤ M)
    (hB : B ≤ Λ/(N*m*r*W)) (hgrad : X + m⁻¹*Y ≤ Λ/(N*r^2))
    (hgradFast : r ≤ 2*m → X + m⁻¹*Y ≤ Λ/(N*r^2*W))
    (hBv : B ≤ Λ*V/(N*m*r^2)) (hXv : X ≤ Λ*V/(N*r^3))
    (hYv : Y ≤ Λ*(r+m)*V/(N*r^3))
    (hf : f ≤ B+X*b+Y*e)
    (hg : r < R → ‖u‖ < U → S < ‖u‖ → 0 < V → f ≤ g)
    (hg0 : 0 ≤ g) :
    f ≤ min (shortAvgClipCoeff N m r M Λ * V')
        (2*Λ/(N*m*R)+2*Λ/(N*m*ε*U)) +
      (if r < R ∧ ‖u‖ ≤ S ∧ 0 < V then 2*Λ/(N*m*r) else 0) +
      (if r < R ∧ ‖u‖ < U ∧ S < ‖u‖ ∧ 0 < V then g else 0) := by
  subst W
  have hA := shortAvg_clip_coeff_nonneg hN hm hr hM hΛ
  have hrow : 0 ≤ min (shortAvgClipCoeff N m r M Λ * V')
      (2*Λ/(N*m*R)+2*Λ/(N*m*ε*U)) := le_min (mul_nonneg hA hV') (by positivity)
  have hslow : 0 ≤ if r < R ∧ ‖u‖ ≤ S ∧ 0 < V then 2*Λ/(N*m*r) else 0 := by split <;> positivity
  have hmed : 0 ≤ if r < R ∧ ‖u‖ < U ∧ S < ‖u‖ ∧ 0 < V then g else 0 := by
    split
    · exact hg0
    · exact le_rfl
  by_cases hfar : R ≤ r ∨ U ≤ ‖u‖
  · have hc := shortAvg_far_fast_clip_pair hN hm hr hR hε hM hΛ (one_le_angleBr u)
      hU hεr hsc hV hX hY hb he hB hgrad hgradFast hBv hXv hYv
      (shortAvg_far_fast_dichotomy u hRm hm.le hfar)
    linarith [hf.trans hc]
  · have hr' : r < R := lt_of_not_ge fun h => hfar (Or.inl h)
    by_cases hp : 0 < V
    · by_cases hs : ‖u‖ ≤ S
      · have hBn : m*B ≤ Λ/(N*r) := by
          have h1 := one_le_angleBr u
          calc
            _ ≤ m*(Λ/(N*m*r*angleBr u)) := mul_le_mul_of_nonneg_left hB hm.le
            _ = Λ/(N*r*angleBr u) := by
              have ha : 0 < angleBr u := zero_lt_one.trans_le h1
              field_simp
            _ ≤ _ := by
              apply div_le_div_of_nonneg_left hΛ (by positivity)
              exact le_mul_of_one_le_right (by positivity) h1
        have hsl := hf.trans (shortAvg_twoBody_pairCap_noGain hN hm hr hΛ hM hX hY hb he hBn hgrad hsc)
        rw [ite_eq_left (show r < R ∧ ‖u‖ ≤ S ∧ 0 < V from ⟨hr',hs,hp⟩)]
        linarith
      · have hu' : ‖u‖ < U := lt_of_not_ge fun h => hfar (Or.inr h)
        have hs' := lt_of_not_ge hs
        rw [ite_eq_left (show r < R ∧ ‖u‖ < U ∧ S < ‖u‖ ∧ 0 < V from ⟨hr',hu',hs',hp⟩)]
        linarith [hg hr' hu' hs' hp]
    · have hv := hf.trans (shortAvg_weighted_local_to_visit hm.le hM hX hY hb he hBv hXv hYv)
      linarith [mul_nonpos_of_nonneg_of_nonpos hA (le_of_not_gt hp)]

/-- Combine the actual original-mark row test and shifted slow count.
For the large shells no result about the shifted occupation is needed. -/
theorem shortAvgOriginalAndSlowRow_sum (c : AvgCtx) {N : ℕ}
    (Z Zs : Config N) (t m r R U S ε M Λ d A : ℝ) (i : Fin N)
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (hclip : (∑ j ∈ Finset.univ.erase i,
      min (shortAvgClipCoeff N m r M Λ * visitTimeR c (4*r) m t (Z i) (Z j))
        (2*Λ/(N*m*R) + 2*Λ/(N*m*ε*U))) ≤ d)
    (hcount : r < R → (((Finset.univ.erase i).filter fun j =>
      ‖(Zs i).2-(Zs j).2‖ ≤ S ∧ 0 < visitTimeR c (3*r) m t (Zs i) (Zs j)).card : ℝ) ≤ A) :
    (∑ j ∈ Finset.univ.erase i, shortAvgOriginalAndSlowRow c Z Zs t m r R U S ε M Λ i j) ≤
      d + A*(2*Λ/(N*m*r)) := by
  classical
  have hC : 0 ≤ 2*Λ/((N : ℝ)*m*r) := by positivity
  simp only [shortAvgOriginalAndSlowRow, Finset.sum_add_distrib]
  refine add_le_add hclip ?_
  by_cases hs : r < R
  · simp only [hs, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount hs) hC
  · simp only [hs, false_and, ite_false, Finset.sum_const_zero]
    exact mul_nonneg hA hC

/-- Convert the chosen pointwise slopes into the exact neighbourhood
hypotheses of the actual remainder shell reduction. No differentiation
of the pointwise minimum or of the chosen witnesses is involved. -/
theorem shortAvg_mixed_neighbourhood {P : Phase → ℝ} {z : Phase} {r C X₀ X₁ Y₀ Y₁ : ℝ}
    (hr : 0 < r)
    (hx₀ : ∀ x : Pos, ‖x-z.1‖ < r/2 → |P (x,z.2)-P z| ≤ (X₀+C)*‖x-z.1‖)
    (hx₁ : ∀ x : Pos, ‖x-z.1‖ < r/2 → |P (x,z.2)-P z| ≤ (X₁+C)*‖x-z.1‖)
    (hy₀ : ∀ v : Pos, ‖v-z.2‖ < r/2 → |P (z.1,v)-P z| ≤ (Y₀+C)*‖v-z.2‖)
    (hy₁ : ∀ v : Pos, ‖v-z.2‖ < r/2 → |P (z.1,v)-P z| ≤ (Y₁+C)*‖v-z.2‖) :
    (∀ᶠ x in 𝓝 z.1, ‖P (x,z.2)-P z‖ ≤ (min X₀ X₁+C)*‖x-z.1‖) ∧
    (∀ᶠ v in 𝓝 z.2, ‖P (z.1,v)-P z‖ ≤ (min Y₀ Y₁+C)*‖v-z.2‖) := by
  constructor
  · filter_upwards [Metric.ball_mem_nhds z.1 (show 0 < r/2 by positivity)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Real.norm_eq_abs]
    exact shortAvg_mixed_increment (hx₀ x hx) (hx₁ x hx)
  · filter_upwards [Metric.ball_mem_nhds z.2 (show 0 < r/2 by positivity)] with v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    rw [Real.norm_eq_abs]
    exact shortAvg_mixed_increment (hy₀ v hv) (hy₁ v hv)

set_option maxHeartbeats 800000 in
/-- Good-time certificate for the actual totalized remainder, once the
chosen local caps, symmetric row budgets and block graph are supplied.
The directed medium costs are retained only on the block's heavy square. -/
theorem shortAvg_actual_good_shell_charge {N : ℕ} (e : PairEnv) {Cb t : ℝ} (hCb : 0 ≤ Cb)
    (Z : Config N) (ev : Fin N → Pos) (S G : Finset (Fin N))
    (hlin : ∀ z z' : Phase,
      e.primP N (mLong e.β e.κ N) t z z' =
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z z' ∧
      e.primB N (mLong e.β e.κ N) t z z' =
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          e.ctx.primBQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z z')
    (BX BV BB A R K M : ℕ → Fin N → Fin N → ℝ) (a d c : ℕ → ℝ)
    (hcert : ∀ k ∈ Finset.range (shellCountLong e.β e.κ N + 1), ∀ i j : Fin N, i ≠ j →
      let P := fun z : Phase => e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z (Z j)
      0 ≤ BX k i j ∧ 0 ≤ BV k i j ∧
      |e.ctx.primBQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Z i) (Z j)| ≤ BB k i j ∧
      (∀ᶠ x in 𝓝 (Z i).1, ‖P (x, (Z i).2) - P (Z i)‖ ≤ BX k i j * ‖x - (Z i).1‖) ∧
      (∀ᶠ v in 𝓝 (Z i).2, ‖P ((Z i).1, v) - P (Z i)‖ ≤ BV k i j * ‖v - (Z i).2‖) ∧
      BB k i j + BX k i j * e.Bi Cb N t Z i + BV k i j * ‖ev i‖ ≤ A k i j + R k i j + M k i j)
    (hrows : ∀ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
      (∑ i, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then 0 else A k i j) ≤ a k ∧
      0 ≤ d k ∧ 0 ≤ c k ∧
      (∀ i j, 0 ≤ R k i j) ∧ (∀ i j, R k i j = R k j i) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, R k i j ≤ d k) ∧
      (∀ i j, 0 ≤ K k i j) ∧ (∀ i j, K k i j = K k j i) ∧
      (∀ i, ∑ j ∈ S.erase i, K k i j ≤ c k) ∧
      (∀ i ∈ S, ∑ j ∈ Finset.univ.erase i, K k i j ≤ c k) ∧
      (∀ i j, 0 ≤ M k i j) ∧ (∀ i j, i ≠ j → M k i j ≤ K k i j)) :
    e.Rlong Cb N t Z ev G ≤
      ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
        (a k + 2*(d k+c k)*(Gᶜ.card : ℝ) +
        ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.erase i, M k i j) := by
  classical
  let I := Finset.range (shellCountLong e.β e.κ N + 1)
  let F := fun k i j => BB k i j + BX k i j * e.Bi Cb N t Z i + BV k i j * ‖ev i‖
  have hcost := shortAvg_Rlong_le_shell_sum e hCb Z ev G BX BV BB hlin
    (fun k hk i j hij => by
      obtain ⟨hx,hv,hb,hxn,hvn,_⟩ := hcert k hk i j hij
      exact ⟨hx,hv,hb,hxn,hvn⟩)
  refine hcost.trans (shortAvg_good_shell_charge I S G A R K M F a d c ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro k hk
    exact (hrows k hk).1
  all_goals
    first
    | exact fun k hk i j hij => (hcert k hk i j hij).2.2.2.2.2
    | intro k hk
      obtain ⟨ha, hd, hc, hR0, hRs, hR, hK0, hKs, hK, hK', hM0, hM⟩ := hrows k hk
      assumption

end CoulombCutoff
