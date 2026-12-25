module

public import ChaosF.Section3.Proofs.CpPreB
public import ChaosF.Section3.Proofs.MkDataB

/-! # Part F, Section 3: the weighted tubes (`refine:cap`), intermediate statements (FILE RfDefs, prefix `rf_`)

Physical units.  `τ0 = ε/W` is the unit of time of the stress theory, `λ = s²/W²`, heights `h` are dimensionless (the tent of height `h`
has the physical half width `h τ0`), `J` is the maximal height `J' = N^γ J0`, `η = L^{-8}`, `L = logScale N`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-! ## Objects -/

structure rf_Par where
  (ε W lam J eta : ℝ)

noncomputable def rf_Par.τ0 (P : rf_Par) : ℝ := P.ε / P.W

structure rf_ParOK (P : rf_Par) : Prop where
  ε_pos : 0 < P.ε
  W_pos : 0 < P.W
  lam_pos : 0 < P.lam
  one_le_J : 1 ≤ P.J
  eta_pos : 0 < P.eta
  eta_le : P.eta ≤ 1

/-- The row `L_i(u) = Σ_{l ∈ A, l ≠ i} μ(r_il/ε)`. -/
noncomputable def rf_L (ε : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : ℝ :=
  ∑ l ∈ A.erase i, Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)

/-- The part of the row below `ρ ε`. -/
noncomputable def rf_Lin (ε ρ : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : ℝ :=
  ∑ l ∈ (A.erase i).filter (fun l => ‖(γ u i).1 - (γ u l).1‖ < ρ * ε), Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)

/-- The part of the row above `ρ ε`. -/
noncomputable def rf_Lout (ε ρ : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : ℝ :=
  ∑ l ∈ (A.erase i).filter (fun l => ρ * ε ≤ ‖(γ u i).1 - (γ u l).1‖), Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)

/-- The full acceleration of the label `i`. -/
noncomputable def rf_acc (ζ : ℝ → ℝ) (ε : ℝ) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ ε ((γ u i).1 - (γ u l).1)

/-- The central part of `[0,T]`. -/
noncomputable def rf_central (P : rf_Par) (T : ℝ) : Set ℝ := Icc (3 * P.J * P.τ0) (T - 3 * P.J * P.τ0)

/-- The tent integral of height `h` at `t`. -/
noncomputable def rf_tent (τ0 h t : ℝ) (f : ℝ → ℝ) : ℝ := ∫ u in (t - h * τ0)..(t + h * τ0), (h * τ0 - |t - u|) * f u

/-- The cell `q` of length `h τ0/16`. -/
noncomputable def rf_cell (τ0 h : ℝ) (q : ℤ) : Set ℝ := Ico (q * (h * τ0 / 16)) ((q + 1) * (h * τ0 / 16))

/-! ## The properties of the trajectories -/

/-- The integrated acceleration is bounded by the row (`|v̇_i| ≲ λ L_i + λ`). -/
def rf_VelProp (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T C1 Ea ev : ℝ) : Prop :=
  ∀ i ∈ A, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc t₁ T,
    (∫ u in t₁..t₂, ‖rf_acc ζ P.ε γ i u‖) ≤ (∫ u in t₁..t₂, (C1 * (P.lam * P.W / P.τ0) * rf_L P.ε A γ i u + Ea)) + ev

/-- `sel:local` on tents (`tent_unif`). -/
def rf_TentProp (P : rf_Par) (ρ : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) : Prop :=
  ∀ i ∈ A, ∀ t h : ℝ, 0 < h → Icc (t - h * P.τ0) (t + h * P.τ0) ⊆ Icc 0 T → P.lam * h ^ 2 ≤ P.eta →
    P.lam / P.τ0 ^ 2 * rf_tent P.τ0 h t (rf_L P.ε A γ i) ≤ P.eta →
    P.lam / P.τ0 ^ 2 * rf_tent P.τ0 h t (rf_Lin P.ε ρ A γ i) ≤ P.eta / 2

/-- `refine:row`; `Rw = Λ k²`. -/
def rf_RowProp (P : rf_Par) (ρ : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (T Rw : ℝ) : Prop :=
  (∫ u in (0 : ℝ)..T, ∑ i ∈ A, (rf_Lout P.ε ρ A γ i u) ^ 2) ≤ Rw * (P.τ0 / P.lam)

/-- Kinetic incidence; `Kn = Λ k²`. -/
def rf_KinProp (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T Kn : ℝ) : Prop :=
  ∀ R, P.ε ≤ R → Work.pairs (fun _ => A) T (fun u i l => if ‖(γ u i).1 - (γ u l).1‖ ≤ R then
    min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.W * ‖(γ u i).2 - (γ u l).2‖) else 0) ≤ Kn * P.W * R

/-! ## The heights -/

structure rf_Heights (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ) : Prop where
  range : ∀ i ∈ A, ∀ t ∈ rf_central P T, 1 ≤ H i t ∧ H i t ≤ P.J
  tent : ∀ i ∈ A, ∀ t ∈ rf_central P T, P.lam / P.τ0 ^ 2 * rf_tent P.τ0 (H i t) t (rf_L P.ε A γ i) ≤ P.eta
  sat : ∀ i ∈ A, ∀ t ∈ rf_central P T, H i t < P.J → P.eta ≤ P.lam / P.τ0 ^ 2 * rf_tent P.τ0 (H i t) t (rf_L P.ε A γ i)
  /-- variation of the velocity on the central half of the tent -/
  osc : ∀ i ∈ A, ∀ t ∈ rf_central P T,
    (∫ u in (t - H i t * P.τ0 / 2)..(t + H i t * P.τ0 / 2), ‖rf_acc ζ P.ε γ i u‖) ≤ P.W / (100 * H i t)

/-! ## The boxes -/

/-- `n` slabs `[α + m a, min β (α + (m+1) a))` with their boxes and sources. -/
structure rf_Box where
  (U w s a α β : ℝ)
  (n : ℕ)
  (𝒞 : ℕ → Finset cp_Lat)
  (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos)
  (J : Finset ℝ)

namespace rf_Box
variable (B : rf_Box)
def M : Finset ℕ := Finset.range B.n
noncomputable def σ (m : ℕ) : ℝ := B.α + m * B.a
noncomputable def σ' (m : ℕ) : ℝ := min B.β (B.α + (m + 1) * B.a)
/-- the endpoints -/
noncomputable def E : Finset ℝ := B.M.image B.σ ∪ B.M.image B.σ'
end rf_Box

/-- The hypotheses of `cp_pre` on the sources, and positivity; `T` is the prefix time. -/
structure rf_BoxOK (N : ℕ) (P : rf_Par) (T Lc Vb : ℝ) (B : rf_Box) : Prop where
  U_pos : 0 < B.U
  Vb_nn : 0 ≤ Vb
  Vb_small : 8 * (Vb * T) ≤ B.U
  w_pos : 0 < B.w
  w_le : B.w ≤ P.W
  a_pos : 0 < B.a
  s_pos : 0 < B.s
  s_sq : B.s ^ 2 = P.lam * P.W ^ 2
  le : B.α ≤ B.β
  central : 3 * P.J * P.τ0 ≤ B.α ∧ B.β ≤ T - 3 * P.J * P.τ0
  n_le : ∀ m < B.n, B.α + m * B.a ≤ B.β
  n_ge : B.β ≤ B.α + B.n * B.a
  n_card : (B.n : ℝ) ≤ (B.β - B.α) / B.a + 1
  J_sub : ∀ x ∈ B.J, x ∈ Icc 0 T
  J_end : ∀ m ∈ B.M, B.σ m ∈ B.J ∧ B.σ' m ∈ B.J
  c1 : ∀ m ∈ B.M, ∀ e ∈ B.𝒞 m, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ T → Disjoint (Ioo a' b') (B.J : Set ℝ) →
    ContDiffOn ℝ 1 (B.X m e) (Icc a' b') ∧ ContDiffOn ℝ 1 (B.V m e) (Icc a' b')
  cont : ∀ m ∈ B.M, ∀ e ∈ B.𝒞 m, Continuous (B.X m e) ∧ Continuous (B.V m e)
  deriv : ∀ u ∈ Ioo 0 T, u ∉ B.J → ∀ m ∈ B.M, ∀ e ∈ B.𝒞 m, HasDerivAt (B.X m e) (B.Xd m e u) u ∧
    HasDerivAt (B.V m e) (B.Vd m e u) u ∧ ‖B.Vd m e u‖ ≤ Vb ∧ 16 * Lc * ‖B.Xd m e u - B.V m e u‖ ≤ B.U / 8
  pos : ∀ u ∈ Icc 0 T, ∀ m ∈ B.M, ∀ e ∈ B.𝒞 m, B.U / 4 ≤ ‖B.w • (mx_pt e).2 - B.V m e u‖ ∧
    ‖B.w • (mx_pt e).2 - B.V m e u‖ ≤ 8 * B.U ∧ ‖B.X m e u‖ ≤ (N : ℝ) ^ 6
  osc : ∀ u ∈ Icc 0 T, ∀ u' ∈ Icc 0 T, ∀ m ∈ B.M, ∀ e ∈ B.𝒞 m, ‖B.V m e u - B.V m e u'‖ ≤ B.U / 8

/-- The density of `ν_i`: `(U/s²) Q'_i + 1_slabs / a`. -/
noncomputable def rf_f (P : rf_Par) (B : rf_Box) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : ℝ :=
  B.U / B.s ^ 2 * cp_Qp P.ε B.s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (γ u i).1 (γ u i).2 +
    ∑ _m ∈ B.M.filter (fun m => u ∈ Ico (B.σ m) (B.σ' m)), B.a⁻¹

/-! ## The numerical conditions of the refined estimate -/

structure rf_Num (N : ℕ) (P : rf_Par) (B : rf_Box) (J0 k C1 Ea ev Xm : ℝ) (K : ℕ) : Prop where
  logN : 100 ≤ logScale N
  par : rf_ParOK P
  eta_eq : P.eta = logScale N ^ (-(8 : ℝ))
  C1_nn : 0 ≤ C1
  C1_small : 1000 * (C1 * P.eta) ≤ 1
  Ea_nn : 0 ≤ Ea
  ev_nn : 0 ≤ ev
  ext_small : (Ea * P.J * P.τ0 + ev) * P.J ≤ P.W / 200
  one_le_k : 1 ≤ k
  lam_k : P.lam * k ≤ P.eta
  lam_J : P.lam * P.J ^ 2 ≤ P.eta
  one_le_J0 : 1 ≤ J0
  J0_le : J0 ≤ P.J
  w_eq : B.w = P.W / J0
  W_le_U : P.W ≤ B.U
  Lw : logScale N ^ 2 * (P.W / J0) ≤ B.U / 16
  slabs : P.J * P.τ0 ≤ B.a * max 1 B.U
  logR : Real.log (2 + 2 * ((N : ℝ) ^ 6 + Xm) / P.ε) ≤ 100 * logScale N
  tail : B.U * P.J / P.W * Real.exp (-(logScale N) ^ 2 / 4) ≤ 1
  Xm_nn : 0 ≤ Xm
  K_v : 2 * Xm / P.W ≤ 2 ^ K
  K_J : P.J ≤ 2 ^ K
  K_R : 1 + 2 * Xm / P.ε ≤ 2 ^ K

/-! ## The pieces of the refined estimate -/

/-- RfTent: the heights. -/
def rf_tentStmt : Prop :=
  ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (B : rf_Box) (J0 k C1 Ea ev Xm : ℝ) (K : ℕ),
    Cutoff ζ → rf_Num N P B J0 k C1 Ea ev Xm K → Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → (A.card : ℝ) ≤ k →
    rf_VelProp ζ P A γ T C1 Ea ev → ∃ H : Fin N → ℝ → ℝ, rf_Heights ζ P A γ T H

/-- An instance `(i, cell q)` short at the scale `h`. -/
def rf_isShort (P : rf_Par) (A : Finset (Fin N)) (T : ℝ) (H : Fin N → ℝ → ℝ) (h : ℝ) (i : Fin N) (q : ℤ) : Prop :=
  i ∈ A ∧ ∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t ∧ H i t ≤ 2 * h ∧ H i t < P.J

/-- RfShort: `O(k h³)` short instances. -/
def rf_shortStmt : Prop :=
  ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ) (B : rf_Box)
    (J0 k C1 Ea ev Xm ρ Rw : ℝ) (K : ℕ), Cutoff ζ → rf_Num N P B J0 k C1 Ea ev Xm K →
    Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → rf_Heights ζ P A γ T H → rf_TentProp P ρ A γ T →
    rf_RowProp P ρ A γ T Rw → ∀ h : ℝ, 1 ≤ h → h ≤ P.J → ∀ S : Finset (Fin N × ℤ),
      (∀ p ∈ S, rf_isShort P A T H h p.1 p.2) → (S.card : ℝ) ≤ 10000 * Rw * P.lam * h ^ 3 / P.eta ^ 2

/-- A kinetic instance `(i, l, cell q)` with speed `≈ W/h` and separation `< 2 R ε`. -/
def rf_isKin (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ) (h R : ℝ) (i l : Fin N) (q : ℤ) : Prop :=
  i ∈ A ∧ l ∈ A ∧ i ≠ l ∧ ∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t ∧ h ≤ H l t ∧
    P.W / (2 * h) < ‖(γ t i).2 - (γ t l).2‖ ∧ ‖(γ t i).2 - (γ t l).2‖ ≤ P.W / h ∧ 1 + ‖(γ t i).1 - (γ t l).1‖ / P.ε < 2 * R

/-- RfKin: `O(k² R max(1,h))` kinetic instances. -/
def rf_kinStmt : Prop :=
  ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ) (B : rf_Box)
    (J0 k C1 Ea ev Xm Kn : ℝ) (K : ℕ), Cutoff ζ → rf_Num N P B J0 k C1 Ea ev Xm K →
    Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → rf_Heights ζ P A γ T H → rf_KinProp P A γ T Kn →
    ∀ h R : ℝ, 0 < h → h ≤ P.J → 1 ≤ R → ∀ S : Finset (Fin N × Fin N × ℤ),
      (∀ p ∈ S, rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) → (S.card : ℝ) ≤ 2000 * Kn * R * max 1 h

/-- The charge `ν_i` of a cell. -/
noncomputable def rf_nu (α β h τ0 : ℝ) (q : ℤ) (f : ℝ → ℝ) (E : Finset ℝ) : ℝ :=
  (∫ u in rf_cell τ0 h q ∩ Icc α β, f u) + ((E.filter (fun τ => τ ∈ rf_cell τ0 h q)).card : ℝ)

/-- RfNu: `refine:nu`. -/
def rf_nuStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ)
    (B : rf_Box) (J0 k C1 Ea ev Xm Vb : ℝ) (K : ℕ), Cutoff ζ → rf_Num N P B J0 k C1 Ea ev Xm K →
    Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → (∀ i, ∀ u ∈ Icc 0 T, ‖γ u i‖ ≤ Xm) →
    rf_BoxOK N P T (100 * logScale N) Vb B → rf_Heights ζ P A γ T H →
    ∀ i ∈ A, ∀ h : ℝ, 0 < h → h ≤ P.J → ∀ q : ℤ, (∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t) →
      rf_nu B.α B.β h P.τ0 q (rf_f P B γ i) B.E ≤ C * logScale N ^ 13 * max 1 B.U * (1 + J0 * min 1 (1 / h))

/-- RfPairs: the sum over the ordered pairs (L2726-2780), for abstract densities. -/
def rf_pairsStmt : Prop :=
  ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ) (B : rf_Box)
    (J0 k C1 Ea ev Xm Cs Ck Bn α β : ℝ) (K : ℕ) (f : Fin N → ℝ → ℝ) (E : Finset ℝ), Cutoff ζ →
    rf_Num N P B J0 k C1 Ea ev Xm K → Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → (A.card : ℝ) ≤ k →
    (∀ i, ∀ u ∈ Icc 0 T, ‖γ u i‖ ≤ Xm) → rf_Heights ζ P A γ T H → 0 ≤ Cs → 0 ≤ Ck → 0 ≤ Bn →
    (∀ h : ℝ, 1 ≤ h → h ≤ P.J → ∀ S : Finset (Fin N × ℤ), (∀ p ∈ S, rf_isShort P A T H h p.1 p.2) →
      (S.card : ℝ) ≤ Cs * k * h ^ 3) →
    (∀ h R : ℝ, 0 < h → h ≤ P.J → 1 ≤ R → ∀ S : Finset (Fin N × Fin N × ℤ),
      (∀ p ∈ S, rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) → (S.card : ℝ) ≤ Ck * k ^ 2 * R * max 1 h) →
    α ≤ β → 3 * P.J * P.τ0 ≤ α → β ≤ T - 3 * P.J * P.τ0 → (∀ τ ∈ E, τ ∈ Icc α β) →
    (∀ i ∈ A, ∀ u, 0 ≤ f i u) → (∀ i ∈ A, IntervalIntegrable (f i) volume α β) →
    (∀ i ∈ A, ∀ h : ℝ, 0 < h → h ≤ P.J → ∀ q : ℤ, (∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t) →
      rf_nu α β h P.τ0 q (f i) E ≤ Bn * (1 + J0 * min 1 (1 / h))) →
    (∑ i ∈ A, ((∫ u in α..β, P.lam * rf_L P.ε A γ i u * f i u) + ∑ τ ∈ E, P.lam * rf_L P.ε A γ i τ)) ≤
      64 * P.eta / P.J ^ 2 * (∑ i ∈ A, ((∫ u in α..β, f i u) + E.card)) +
        2000 * ((K : ℝ) + 1) ^ 2 * (Cs + Ck) * Bn * k * P.J

/-- The refined estimate on the trajectories (`rf_row`). -/
def rf_rowStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (B : rf_Box)
    (J0 k Λ C1 Ea ev Xm Vb ρ : ℝ) (K : ℕ), Cutoff ζ → rf_Num N P B J0 k C1 Ea ev Xm K → 0 ≤ Λ →
    Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → (A.card : ℝ) ≤ k → (∀ i, ∀ u ∈ Icc 0 T, ‖γ u i‖ ≤ Xm) →
    rf_VelProp ζ P A γ T C1 Ea ev → rf_TentProp P ρ A γ T → rf_RowProp P ρ A γ T (Λ * k ^ 2) →
    rf_KinProp P A γ T (Λ * k ^ 2) → rf_BoxOK N P T (100 * logScale N) Vb B →
    (∑ i ∈ A, ((∫ u in B.α..B.β, P.lam * rf_L P.ε A γ i u * rf_f P B γ i u) + ∑ τ ∈ B.E, P.lam * rf_L P.ε A γ i τ)) ≤
      64 * P.eta / P.J ^ 2 * (∑ i ∈ A, ((∫ u in B.α..B.β, rf_f P B γ i u) + B.E.card)) +
        C * ((K : ℝ) + 1) ^ 2 * (Λ / P.eta ^ 2) * logScale N ^ 13 * max 1 B.U * k * P.J

/-! ## The block level -/

/-- A family of straight tubes of length `len`, width `W'` and speed `U` with weights of total mass `≤ bound` which dominates on `[α,β]`. -/
def rf_Fam (D : Block N) (H : Entries N) (K' U len W' M bound α β : ℝ) : Prop :=
  ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
    (∀ e, 0 ≤ ω e ∧ (∃ z : Phase, ‖z‖ ≤ M ∧ (τ e).path = fun u => (z.1 + u • z.2, z.2)) ∧ 0 ≤ (τ e).start ∧
      (τ e).start + (τ e).len ≤ 3 * sc eH N ∧ (τ e).len = len ∧ (τ e).B = W' ∧ (τ e).U = U) ∧
    ∑ e, ω e ≤ bound ∧
    ∀ j, D.kind j = .primary → ∀ t₁ ∈ Icc α β, ∀ t₂ ∈ Icc t₁ β, t₂ ≤ H.entry D j →
      H.shellImpulse D U t₁ t₂ j ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j)), ω e

/-- The maximal height `J' = N^γ J₂` with `γ = 10⁻⁵`. -/
noncomputable def rf_Jc (N : ℕ) (g : ℝ) : ℝ := (N : ℝ) ^ (1 / 100000 : ℝ) * J2 N g

/-- The parameters of the stress theory on a block. -/
noncomputable def rf_par (D : Block N) (g : ℝ) : rf_Par :=
  ⟨D.ε, sc eW N, charge N / D.ε / (sc eW N) ^ 2, rf_Jc N g, logScale N ^ (-(8 : ℝ))⟩

/-- `∫ Σ_{i ∈ cur} Q'_i`. -/
noncomputable def rf_QQ (D : Block N) (H : Entries N) (n : ℕ) (t : ℝ) (B : rf_Box) : ℝ :=
  ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members (H.before D n) (H.entry D) u,
    cp_Qp D.ε B.s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (D.γ u i).1 (D.γ u i).2

/-- The statement of `capacity` (Section3/Mixed.lean), for one value of `ma`. -/
def rf_CapStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ ma : ℕ) : Prop :=
  ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
    ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g U : ℝ), IsLevel N g → cStar ≤ g → Uc N r g / 2 ≤ U → U ≤ (N : ℝ) ^ 5 →
      ∀ u₀ a t₂ : ℝ, 0 ≤ u₀ → (N : ℝ) ^ (-(ma : ℝ)) ≤ a → a ≤ 2 * sc eH N → t₂ ∈ Icc u₀ (min t (u₀ + a)) →
        ∀ (𝒞 : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (j : (Fin 3 → ℤ) × (Fin 3 → ℤ) → Fin N), (∀ e ∈ 𝒞, D.kind (j e) = .primary) →
          ∑ e ∈ 𝒞, U / (charge N / D.ε) * (∫ u in u₀..(min t₂ (max u₀ (H.entry D (j e)))), ∑ i ∈ (H.cur D u).filter (fun i => D.r u i (j e) ≤ D.bj (j e) ∧
              U / 2 ≤ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ∧ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ≤ 2 * U ∧
              ∀ c : Fin 3, ⌊((D.γ u i).1 c - (u - u₀) * (D.γ u i).2 c) / (a * sc eW N)⌋ = e.1 c ∧ ⌊(D.γ u i).2 c / sc eW N⌋ = e.2 c), D.F u i (j e)) ≤
            C * logScale N ^ m * D.k

/-- RfSlab: one slab (or a subdivision) from `capacity`. -/
def rf_slabStmt : Prop :=
  ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (T pad Cf cf : ℝ) (m₀ m₁ : ℕ), rf_CapStmt ζ T pad Cf cf m₀ m₁ 10 →
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C K' : ℝ, 0 < C ∧ 0 < K' ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ (r : Bool) (g : ℝ), IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U := 2 ^ l * (Uc N r g / 2)
        U ≤ (N : ℝ) ^ 5 → ∀ σ ∈ Icc 0 t, ∀ a' : ℝ, (N : ℝ) ^ (-(10 : ℝ)) ≤ a' → a' * Jr N r g ≤ thetaR N r g / max 1 U →
          rf_Fam D H K' U (thetaR N r g / max 1 U) (K' * (thetaR N r g * sc eW N / Jr N r g)) ((N : ℝ) ^ m)
            (C * logScale N ^ m * (D.k * (charge N / D.ε) / U)) σ (min t (σ + a'))

/-- RfBox: the boxes of the central slabs, their sources, and the tubes. -/
def rf_boxStmt : Prop :=
  ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (T pad Cf cf : ℝ) (m₀ m₁ : ℕ),
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C K' : ℝ, 0 < C ∧ 0 < K' ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U := 2 ^ l * (Uc N false g / 2)
        U ≤ (N : ℝ) ^ 5 → 3 * rf_Jc N g * (rf_par D g).τ0 ≤ t - 3 * rf_Jc N g * (rf_par D g).τ0 →
          ∃ (B : rf_Box) (Vb : ℝ), B.U = U ∧ B.w = sc eW N / J2 N g ∧ B.s = Real.sqrt (charge N / D.ε) ∧
            B.a = thetaR N false g / max 1 U ∧ B.α = 3 * rf_Jc N g * (rf_par D g).τ0 ∧ B.β = t - 3 * rf_Jc N g * (rf_par D g).τ0 ∧
            rf_BoxOK N (rf_par D g) t (100 * logScale N) Vb B ∧
            rf_Fam D H K' U B.a (K' * (thetaR N false g * sc eW N / Jr N false g)) ((N : ℝ) ^ m)
              (C * rf_QQ D H n t B) B.α B.β

/-- RfQ: the estimate of `∫ΣQ'` on the central slabs (`cp_pre` and `rf_row`).  The exponent `p` of the logarithm does not depend on `K`, `CR`;
the constants do not depend on the bound `Vb` of the reference acceleration (`8 Vb t ≤ U` is in `rf_BoxOK`). -/
def rf_qStmt : Prop :=
  ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (T pad Cf cf : ℝ) (m₀ m₁ : ℕ),
    ∃ p : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U := 2 ^ l * (Uc N false g / 2)
        U ≤ (N : ℝ) ^ 5 → ∀ (B : rf_Box) (Vb : ℝ), B.U = U → B.w = sc eW N / J2 N g → B.s = Real.sqrt (charge N / D.ε) →
          B.a = thetaR N false g / max 1 U → rf_BoxOK N (rf_par D g) t (100 * logScale N) Vb B →
          rf_QQ D H n t B ≤ C * logScale N ^ p * (D.k * (charge N / D.ε) / U) * sc (Tr false g * eP) N * max 1 U

/-- RfVel: the integrated acceleration of a label of the current set. -/
def rf_velStmt : Prop :=
  ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ), RegK T pad Cf cf K → 1 ≤ CR →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ i ∈ H.before D n, ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t,
        (∫ u in t₁..t₂, ‖rf_acc D.ζ D.ε D.γ i u‖) ≤
          (∫ u in t₁..t₂, (C * (charge N / D.ε ^ 2) * rf_L D.ε (H.before D n) D.γ i u +
            C * (1 + logScale N ^ 3 * (charge N / D.ε ^ 2)))) + C * (N : ℝ) ^ (-(10 : ℝ))

/-- The statement of `weighted_tubes` (Section3/Mixed.lean). -/
def rf_TubesStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) : Prop :=
  ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C K' : ℝ, 0 < C ∧ 0 < K' ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
    ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g : ℝ), IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U := 2 ^ l * (Uc N r g / 2)
      U ≤ (N : ℝ) ^ 5 → ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
        (∀ e, 0 ≤ ω e ∧ (∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ (τ e).path = fun u => (z.1 + u • z.2, z.2)) ∧ 0 ≤ (τ e).start ∧ (τ e).start + (τ e).len ≤ 3 * sc eH N ∧
          (τ e).len = thetaR N r g / max 1 U ∧ (τ e).B = K' * (thetaR N r g * sc eW N / Jr N r g) ∧ (τ e).U = U) ∧
        ∑ e, ω e ≤ C * logScale N ^ m * (D.k * (charge N / D.ε) * sc (Tr r g * eP) N / min 1 U) ∧
        ∀ j, D.kind j = .primary → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ H.entry D j →
          H.shellImpulse D U t₁ t₂ j ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j)), ω e

end ChaosF.Proofs
