/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sebastian Graf
*/
#pragma once

namespace lean {
/* Must be called before the memory of a compacted region is released. */
void const_cache_region_freed();
}
