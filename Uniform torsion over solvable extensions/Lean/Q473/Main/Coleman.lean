import Q473.DepthBridge.ProductEntry

namespace Q473.Main
open Q473.DepthBridge
abbrev FixedDimension (n d : ℕ) :=
  {i : ProductEntry n d // i.variety.dim = n}
end Q473.Main
