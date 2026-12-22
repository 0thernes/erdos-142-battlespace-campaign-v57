import Lake
open Lake DSL

package «erdos-142-battlespace-campaign-v57» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib Campaign where
  roots := #[`Campaign]
