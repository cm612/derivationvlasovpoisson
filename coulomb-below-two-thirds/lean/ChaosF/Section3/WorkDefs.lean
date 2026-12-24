module

public import ChaosF.Section3.SparseDefs
public import ChaosF.Section2.LikelihoodDefs

/-! # Part F: the work estimates (Sections 10 to 12 in physical units, as used in Sections 3, 4 and 8), definitions

`U` is the unit of speed (`U = W` in the applications), `λ = s²/U²`, `s² = q/ε`.  `A` is a fixed set of at most `k` labels, `entry` gives an increasing subset
`B(u) = {i ∈ A : entry i ≤ u}` (`Sparse.members`).  All particles solve the Newton equations on `[0, tf]`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace Work

variable {N : ℕ}

/-- The parameters: speed unit, core radius, bound for the number of labels, horizon in units `ε/U`, and the constant `κ` of the integrated occupation condition. -/
structure Pars where
  (U ε k Th κ : ℝ)

/-- The physical acceleration of `i` by the labels outside `S`. -/
noncomputable def acc (ζ : ℝ → ℝ) (ε : ℝ) (S : Finset (Fin N)) (Z : Config N) (i : Fin N) : Pos :=
  charge N • ∑ l ∈ Finset.univ.filter (fun l => l ∉ S ∧ l ≠ i), coreForce ζ ε ((Z i).1 - (Z l).1)

/-- `III:eq:data`, `II:eq:units` and `V:negative` in physical units, with constants `C₀`, powers `Δ` and `N^D`. -/
structure Data (ζ : ℝ → ℝ) (P : Pars) (Δ C₀ : ℝ) (D : ℕ) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ) : Prop where
  pos : 0 < P.U ∧ 0 < P.ε ∧ 1 ≤ P.k ∧ 0 ≤ P.κ
  poly : (N : ℝ) ^ (-(D : ℝ)) ≤ P.U ∧ P.U ≤ (N : ℝ) ^ (D : ℝ) ∧ (N : ℝ) ^ (-(D : ℝ)) ≤ P.ε ∧ P.ε ≤ 1
  card : (A.card : ℝ) ≤ P.k
  small : P.k * (charge N / P.ε / P.U ^ 2) ≤ (N : ℝ) ^ (-Δ)
  horizon : 0 ≤ tf ∧ tf ≤ P.Th * (P.ε / P.U) ∧ P.k ≤ P.Th ∧ P.Th ≤ (N : ℝ) ^ (1 / 2 : ℝ)
  system : Sparse.IsSystem ζ P.ε Finset.univ 0 tf γ (fun _ _ => 0)
  box : ∀ i, ∀ t ∈ Icc 0 tf, ‖γ t i‖ ≤ (N : ℝ) ^ (D : ℝ)
  exterior : ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ‖acc ζ P.ε A (γ u) i‖ ≤ C₀ * P.k * P.U
  exteriorB : ∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u, ‖acc ζ P.ε (Sparse.members A entry u) (γ u) i‖ ≤ C₀ * P.k * P.U
  outside : ∀ i ∈ A, ∀ t₁ ∈ Icc 0 tf, ∀ t₂ ∈ Icc t₁ tf,
    ∫ u in t₁..t₂, ∑ l ∈ Finset.univ.filter (fun l => l ∉ A), ((1 + ‖(γ u i).1 - (γ u l).1‖ / P.ε) ^ 3)⁻¹ ≤
      C₀ * (logScale N ^ 4 * (t₂ - t₁) + P.κ * (P.ε / P.U))
  outside_small : P.κ * Real.sqrt (charge N / P.ε / P.U ^ 2) ≤ (N : ℝ) ^ (-Δ)

/-- `s = √(q/ε)`. -/
noncomputable def s (P : Pars) (N : ℕ) : ℝ := Real.sqrt (charge N / P.ε)

/-- The factor `k^{3/2} U s + k² s²`. -/
noncomputable def gain (P : Pars) (N : ℕ) : ℝ := P.k ^ (3 / 2 : ℝ) * P.U * s P N + P.k ^ 2 * s P N ^ 2

/-- A pair integral over the current subset, each pair once. -/
noncomputable def pairs (S : ℝ → Finset (Fin N)) (tf : ℝ) (G : ℝ → Fin N → Fin N → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..tf, ∑ i ∈ S u, ∑ l ∈ (S u).filter (fun l => i < l), G u i l

/-- The estimates for the fixed set `A` (`III:eq:CIgoals`, `III:eq:fast`, `III:eq:mix`, `III:cor:growing`, `sel:price`, `refine:row`). -/
structure FixedBounds (ζ : ℝ → ℝ) (P : Pars) (A : Finset (Fin N)) (γ : ℝ → Config N) (tf Λ : ℝ) : Prop where
  fast : pairs (fun _ => A) tf (fun u i l => if P.U ≤ ‖(γ u i).2 - (γ u l).2‖ then Sparse.pairF ζ P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖ else 0) ≤
    Λ * P.k ^ 2 * s P N ^ 2
  work : pairs (fun _ => A) tf (fun u i l => Sparse.pairF ζ P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖) ≤ Λ * P.k ^ 2 * P.U * s P N
  triple : ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ l ∈ A.erase i,
      Sparse.pairF ζ P.ε (γ u) i l * Sparse.mu (‖(γ u i).1 - (γ u j).1‖ / P.ε) ≤ Λ * P.k ^ 2 * P.U
  /-- Kinetic incidence at every radius `R ≥ ε`: `III:eq:fast`. -/
  kinetic : ∀ R, P.ε ≤ R → pairs (fun _ => A) tf (fun u i l => if ‖(γ u i).1 - (γ u l).1‖ ≤ R then
      min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.U * ‖(γ u i).2 - (γ u l).2‖) else 0) ≤ Λ * P.k ^ 2 * P.U * R
  /-- `sel:price`, on every subinterval. -/
  price : ∀ t₁ ∈ Icc 0 tf, ∀ t₂ ∈ Icc t₁ tf, ∫ u in t₁..t₂, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) ≤ Λ * P.k ^ 2 * min (s P N ^ 2 * (t₂ - t₁)) (Real.sqrt (charge N * P.U * (t₂ - t₁)))
  /-- `refine:row`: the rows of `μ` above `ρ ε`, `ρ = L^{-18/σ_*}`, in `L²`. -/
  row : ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, (∑ l ∈ (A.erase i).filter (fun l => logScale N ^ (-(18 / sigmaStar)) * P.ε ≤ ‖(γ u i).1 - (γ u l).1‖),
      Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ^ 2 ≤ Λ * P.k ^ 2 * P.U * (P.ε / s P N ^ 2)

/-- A scalar test `g(u,x,v)`, smooth in `(x,v)`, piecewise `C¹` in time together with its first two velocity derivatives, with finitely many jump times. -/
structure Test (tf : ℝ) (g : ℝ → Phase → ℝ) (J : Finset ℝ) : Prop where
  smooth : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u)
  jumps : ∀ t ∈ J, t ∈ Icc 0 tf
  time : ∀ i ≤ 2, ∀ a b, 0 ≤ a → a < b → b ≤ tf → Disjoint (Ioo a b) (J : Set ℝ) →
    ∃ G : ℝ × Phase → Phase [×i]→L[ℝ] ℝ, ContDiffOn ℝ 1 G (Icc a b ×ˢ univ) ∧ ∀ u ∈ Ioo a b, ∀ z, G (u, z) = iteratedFDeriv ℝ i (g u) z

/-- `A_g = D_v g`, `H_g = D_v² g`. -/
noncomputable def Ag (g : ℝ → Phase → ℝ) (u : ℝ) (x v : Pos) : Pos →L[ℝ] ℝ := fderiv ℝ (fun v => g u (x, v)) v
noncomputable def Hg (g : ℝ → Phase → ℝ) (u : ℝ) (x v : Pos) : Pos →L[ℝ] Pos →L[ℝ] ℝ := fderiv ℝ (fun v => Ag g u x v) v
/-- `D H_g`, `D = ∂_u + v·∇_x`. -/
noncomputable def DHg (g : ℝ → Phase → ℝ) (u : ℝ) (x v : Pos) : Pos →L[ℝ] Pos →L[ℝ] ℝ := deriv (fun h : ℝ => Hg g (u + h) (x + h • v) v) 0

/-- The box of the marks and of all mixed points. -/
def Box (N D : ℕ) (x v : Pos) : Prop := ‖x‖ ≤ (N : ℝ) ^ (D : ℝ) ∧ ‖v‖ ≤ (N : ℝ) ^ (D : ℝ)

/-- `[H_g](t, z)`, the difference of the two one-sided limits. -/
noncomputable def jump (g : ℝ → Phase → ℝ) (t : ℝ) (x v : Pos) : Pos →L[ℝ] Pos →L[ℝ] ℝ :=
  Filter.limUnder (nhdsWithin t (Ioi t)) (fun u => Hg g u x v) - Filter.limUnder (nhdsWithin t (Iio t)) (fun u => Hg g u x v)

/-- The signed velocity part `𝒵_v(g)` of the internal work on the growing set (`sel:signed`). -/
noncomputable def Zv (ζ : ℝ → ℝ) (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ) (g : ℝ → Phase → ℝ) : ℝ :=
  pairs (Sparse.members A entry) tf fun u i l =>
    (Ag g u (γ u l).1 (γ u i).2 - Ag g u (γ u l).1 (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))

/-- The full internal work `Z_𝓑(A)` for a vector field `a(u,z)`. -/
noncomputable def ZB (ζ : ℝ → ℝ) (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ) (a : ℝ → Phase → Pos) : ℝ :=
  pairs (Sparse.members A entry) tf fun u i l => inner ℝ (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) (a u (γ u i) - a u (γ u l))

/-- The bumps of `II:eq:test`, divided by the square of the speed unit: `∑_{α : u < t_α} ψ((x - u v - y_α)/(2ℓ)) ψ((v - z_α)/U')`, or without the spatial factor. -/
noncomputable def bumps {n : ℕ} (ψ : Pos → ℝ) (ℓ U' : ℝ) (c : Fin n → Phase) (t : Fin n → ℝ) (spatial : Prop) (u : ℝ) (z : Phase) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α => u < t α), (if spatial then ψ ((2 * ℓ)⁻¹ • (z.1 - u • z.2 - (c α).1)) else 1) * ψ (U'⁻¹ • (z.2 - (c α).2))

end Work

end ChaosF
