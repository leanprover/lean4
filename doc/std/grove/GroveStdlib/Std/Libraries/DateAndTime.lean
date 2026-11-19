/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.Libraries

namespace DateAndTime

end DateAndTime

def dateAndTime : Section where
  id := "date-and-time"
  title := "Date and time"
  types := #[
    ``Std.Time.Nanosecond.Ordinal, ``Std.Time.Nanosecond.Offset, ``Std.Time.Nanosecond.Span,
    ``Std.Time.Nanosecond.Ordinal.OfDay, ``Std.Time.Second.Ordinal, ``Std.Time.Second.Offset,
    ``Std.Time.Minute.Ordinal, ``Std.Time.Minute.Offset, ``Std.Time.Hour.Ordinal,
    ``Std.Time.Hour.Offset, ``Std.Time.Millisecond.Ordinal, ``Std.Time.Millisecond.Offset,
    ``Std.Time.HourMarker, ``Std.Time.PlainTime, ``Std.Time.Day.Ordinal, ``Std.Time.Day.Offset,
    ``Std.Time.Day.Ordinal.OfYear, ``Std.Time.Month.Ordinal, ``Std.Time.Month.Offset,
    ``Std.Time.Month.Quarter, ``Std.Time.Month.Ordinal.Valid, ``Std.Time.Year.Era,
    ``Std.Time.Year.Offset, ``Std.Time.Year.Offset.Valid, ``Std.Time.Weekday,
    ``Std.Time.Weekday.Ordinal, ``Std.Time.Week.Offset, ``Std.Time.Week.OfYear.Ordinal,
    ``Std.Time.Week.Aligned.Ordinal, ``Std.Time.Week.Ordinal, ``Std.Time.ValidDate,
    ``Std.Time.PlainDate, ``Std.Time.Duration, ``Std.Time.WallTime, ``Std.Time.Timestamp,
    ``Std.Time.TimeZone.Offset, ``Std.Time.TimeZone, ``Std.Time.TimeZone.TransitionSpec,
    ``Std.Time.TimeZone.TransitionRule, ``Std.Time.TimeZone.DaylightSavingRule,
    ``Std.Time.TimeZone.RecurringRule, ``Std.Time.TimeZone.UTLocal, ``Std.Time.TimeZone.StdWall,
    ``Std.Time.TimeZone.LocalTimeType, ``Std.Time.TimeZone.Transition,
    ``Std.Time.TimeZone.ZoneRules, ``Std.Time.TimeZone.TZif.Header,
    ``Std.Time.TimeZone.TZif.LocalTimeType, ``Std.Time.TimeZone.TZif.LeapSecond,
    ``Std.Time.TimeZone.TZif.TZifV1, ``Std.Time.TimeZone.TZif.TZifV2, ``Std.Time.TimeZone.TZif.TZif,
    ``Std.Time.Database, ``Std.Time.Database.TZdb, ``Std.Time.Database.TZdb.TZSpec,
    ``Std.Time.Database.WindowsDb, ``Std.Time.PlainDateTime, ``Std.Time.DateTime, ``Std.Time.Text,
    ``Std.Time.Number, ``Std.Time.Fraction, ``Std.Time.Year, ``Std.Time.ZoneId, ``Std.Time.ZoneName,
    ``Std.Time.OffsetX, ``Std.Time.OffsetO, ``Std.Time.OffsetZ, ``Std.Time.DayPeriod,
    ``Std.Time.ExtendedDayPeriod, ``Std.Time.Modifier, ``Std.Time.DayPeriodSymbols,
    ``Std.Time.DateFormatSymbols, ``Std.Time.DateFormat, ``Std.Time.FormatPart,
    ``Std.Time.FormatString, ``Std.Time.Awareness, ``Std.Time.FormatConfig,
    ``Std.Time.GenericFormat, ``Std.Time.TypeFormat, ``Std.Time.FormatType, ``Std.Time.Format
  ]

end GroveStdlib.Std.Libraries