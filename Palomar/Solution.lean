/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import GromovFlatFillingLipschitz3D

/-!
# Solution: Unconditional 3D Gromov Flat Filling-Volume Minimality and Quantitative `L²` Stability for Raw Lipschitz McShane Extensions
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Metric Set Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix MatrixOrder

namespace GromovFlatFillingLipschitz3DChallenge

noncomputable section

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def stdBasis3 : OrthonormalBasis (Fin 3) ℝ R3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv

def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)

def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)

def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}

def closedBox3 (a : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, -a / 2 ≤ x j ∧ x j ≤ a / 2}

def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)

def clmToMat {d : ℕ} (L : Rd d →L[ℝ] Rd d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => L (EuclideanSpace.single j 1) i

def metricPullbackDefect {d : ℕ} (G J : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((G⁻¹ * (Jᵀ * J - G)) * (G⁻¹ * (Jᵀ * J - G))).trace

def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Rd d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))

def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Rd d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)

def AdmissibleCurve {d : ℕ} (Ω : Set (Rd d)) (p q : Rd d) (γ : ℝ → Rd d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ

def riemDist {d : ℕ} (Ω : Set (Rd d)) (g : AnisoMatR d) (p q : Rd d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

def riemVolumeBox (L : ℝ) (g : AnisoMatR 3) : ℝ :=
  ∫ x in boxSetND stdBasis3 L, Real.sqrt (g x).det

theorem gromov_flat_filling_volume_minimality_lipschitz_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) :
    L ^ 3 ≤ riemVolumeBox L g :=
  MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.gromov_flat_filling_volume_minimality_lipschitz_3D
    hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom

theorem gromov_flat_filling_quantitative_stability_lipschitz_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℝ) (Φ : R3 → R3),
      0 < r ∧ r < min η (L / 4) ∧
      ContDiff ℝ 2 Φ ∧
      (∀ x ∈ closedBox3 L, ∀ i : Fin 3,
        dotProduct (gradVec (fun y => Φ y i) x)
          ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) ∧
      (∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ η) ∧
      ∫ x in boxSetND stdBasis3 (L - 2 * r),
          metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
        6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3) + η :=
  MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.gromov_flat_filling_quantitative_stability_lipschitz_3D
    hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom hη

theorem gromov_flat_filling_approx_isometry_lipschitz_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hvol : riemVolumeBox L g = L ^ 3)
    {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℝ) (Φ : R3 → R3),
      0 < r ∧ r < min η (L / 4) ∧
      ContDiff ℝ 2 Φ ∧
      (∀ x ∈ closedBox3 L, ∀ i : Fin 3,
        dotProduct (gradVec (fun y => Φ y i) x)
          ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) ∧
      (∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ η) ∧
      ∫ x in boxSetND stdBasis3 (L - 2 * r),
          metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤ η :=
  MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.gromov_flat_filling_approx_isometry_lipschitz_3D
    hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom hvol hη

theorem euclidean_cube_boundary_filling_witness {L : ℝ} (hL : 0 < L) :
    let g : AnisoMatR 3 := fun _ => 1
    let Ω : Set R3 := Set.univ
    let B : Set R3 := {x ∈ closedBox3 L | ∃ j : Fin 3, x j = L / 2 ∨ x j = -L / 2}
    Continuous g ∧ (∀ x, (g x).PosDef) ∧
    closedBox3 L ⊆ interior Ω ∧ B ⊆ Ω ∧
    (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B) ∧
    (∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ) ∧
    (∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) ∧
    riemVolumeBox L g = L ^ 3 := by
  have hw := MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.euclidean_cube_filling_witness hL
  rcases hw with ⟨hg_c, hg_pd, hQ, _, hfaces, hconn, hdom, hvol⟩
  have hinner : ∀ (j : Fin 3) (x : R3), ⟪stdBasis3 j, x⟫ = x j := fun j x => by
    have heq : stdBasis3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [stdBasis3, EuclideanSpace.basisFun_apply]
    rw [heq]; simp [EuclideanSpace.inner_single_left]
  refine ⟨hg_c, hg_pd, hQ, Set.subset_univ _, fun j y hy => ?_, hconn,
    fun p hp q hq => hdom p hp.1 q hq.1, hvol⟩
  refine ⟨⟨(hfaces j y hy).1, ⟨j, Or.inl ?_⟩⟩, ⟨(hfaces j y hy).2, ⟨j, Or.inr ?_⟩⟩⟩
  · have h := MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.boxPoint_inner_same stdBasis3 j (L / 2) y
    rwa [hinner] at h
  · have h := MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.boxPoint_inner_same stdBasis3 j (-L / 2) y
    rwa [hinner] at h

end
end GromovFlatFillingLipschitz3DChallenge
