//go:build !windows

package lower

import "time"

func oirClock() int64 { return time.Now().UnixNano() }
